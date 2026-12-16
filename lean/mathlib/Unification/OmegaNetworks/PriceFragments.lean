-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceChannels

open Unification.OmegaNetworks.Compression.Rounds

section
/-! Truncate or zero-extend little-endian addresses. -/

namespace Unification.OmegaNetworks.Compression.Assembly.Intervals
open Coloring

private def resize : (n m : ℕ) → Val (word n) → Val (word m)
  | 0, m, _ => Lookup.bits m 0
  | _ + 1, 0, _ => ()
  | n + 1, m + 1, x => (x.1, resize n m x.2)

private theorem resize_value (n m : ℕ) (x : Val (word n)) :
    Lookup.value m (resize n m x) = Lookup.value n x % 2 ^ m := by
  induction n generalizing m with
  | zero => simp [resize, Lookup.value_bits, Lookup.value]
  | succ n ih =>
    cases m with
    | zero => simp [Lookup.value, Nat.mod_one]
    | succ m =>
      have hh := Nat.mod_add_div (Lookup.value n x.2) (2 ^ m)
      rw [← ih] at hh
      have e : Lookup.value (n + 1) x = Lookup.value (m + 1) (resize (n + 1) (m + 1) x) +
          2 ^ (m + 1) * (Lookup.value n x.2 / 2 ^ m) := by
        change x.1.toNat + 2 * Lookup.value n x.2 =
          x.1.toNat + 2 * Lookup.value m (resize n m x.2) + _
        rw [pow_succ']
        nlinarith only [hh]
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Control.value_lt _ _)]

variable (F : Type) [Field F]

private theorem resize_net (n m : ℕ) : DNet F (word n) (word m) (resize n m) (n + m) := by
  induction n generalizing m with
  | zero => simpa [resize] using Lookup.const_net F (word m) (Lookup.bits m 0)
  | succ n ih =>
    cases m with
    | zero => have h := DNet.discard F (word (n + 1)); rw [wd_word] at h; exact h
    | succ m => exact ((DNet.id F .bit).par (ih m)).mono (by simp [wd]; omega)

theorem cheap_shrink {n m t : ℕ} (hn : n ≤ t) (hm : m ≤ t) :
    Cheap F 0 t (.addr n) (.addr m) (shrink m) 2 := by
  refine ⟨n + m, ?_, by simp; ring_nf; omega⟩
  apply Circuit.of_dnet (.refl _) (.refl _) (resize_net F n m)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr, ← code_addr]
  congr 1
  exact Fin.ext (resize_value n m x)

end Unification.OmegaNetworks.Compression.Assembly.Intervals
end

/-! Read both endpoints in the port table, then expand each dyadic level in parallel. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring

namespace Peers
variable {p q : ℕ}

abbrev desc (R : Format) := Format.pair .bit (.pair R R)

def indexRow {R : Format} (v : R.obj → B q) (x : (desc R).obj) : (row q).obj :=
  (x.1, v x.2.1, v x.2.2)

def decode {R : Format} (v : R.obj → B q) (x : B p → (desc R).obj) := eval (indexRow v ∘ x)

def height (p q : ℕ) (R : Format) := max p (max q R.width)
def width (p q : ℕ) (R : Format) := height p q R + 3 * q + 1

theorem zipper (F : Type) [Field F] (p : ℕ) {n t : ℕ} (hp : p ≤ n)
    (A D : Format) (h : A.width + D.width ≤ (100 + t) ^ 2) :
    Cheap F n t (.pair (.vec p A) (.vec p D)) (.vec p (.pair A D))
      (fun x i => (x.1 i, x.2 i)) 4 := by
  have hw : (Format.pair (.vec p A) (.vec p D)).width ≤ 2 ^ p * (100 + t) ^ 2 := by
    rw [Format.width_pair, Format.width_vec, Format.width_vec, ← mul_add]
    exact Nat.mul_le_mul_left _ h
  exact lift F (Cheap.id F hw).zip hp

private theorem index_rows (F : Type) [Field F] (p : ℕ) (R : Format) (v : R.obj → B q) :
    ∀ (n t : ℕ), p ≤ n → max p R.width ≤ n → max p R.width + q + 1 ≤ t →
    Cheap F n t (.vec p (desc R)) (.vec p (row q)) (fun x => indexRow v ∘ x) 25 := by
  intro n t hp hv hu
  have hr : R.width ≤ t := by omega
  have hd : (desc R).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [desc]; ring_nf; omega
  have h := Cheap.id F hd
  have flag₀ := Cheap.map (h := p) (A := desc R) (D := .bit) (fun _ z => z.1) (fun _ => h.fst)
  have src₀ := Cheap.map (h := p) (A := desc R) (D := R) (fun _ z => z.2.1) (fun _ => h.snd.fst)
  have dst₀ := Cheap.map (h := p) (A := desc R) (D := R) (fun _ z => z.2.2) (fun _ => h.snd.snd)
  have tab := (lift F (cheap_table F p R v) hv).widen hu
  have src := (lift F src₀ hp).comp tab
  have dst := (lift F dst₀ hp).comp tab
  have hq : q ≤ t := by omega
  have both := (src.pair dst).comp (zipper F p (t := t) hp (.addr q) (.addr q)
    (by simp; ring_nf; omega))
  have rows := ((lift F flag₀ hp).pair both).comp (zipper F p (t := t) hp .bit
    (.pair (.addr q) (.addr q)) (by simp; ring_nf; omega))
  have result := rows.mono (d := 25) (by decide)
  exact result

theorem cheap_decode (F : Type) [Field F] (p : ℕ) (R : Format) (v : R.obj → B q) :
    Cheap F (height p q R) (width p q R) (.vec p (desc R)) (Perm q) (decode v) 111 := by
  let n := height p q R
  let t := width p q R
  have hq : max p q ≤ n := by unfold n height; omega
  have rows := index_rows F p R v n t (le_max_left _ _) (by unfold n height; omega)
    (by unfold t width height; omega)
  have endp := (lift F (cheap F p q) hq).widen (show max p q + 3 * q ≤ t by
    change _ ≤ n + 3 * q + 1; omega)
  have hr := (rows.comp endp).mono (d := 111) (by decide)
  rw [show eval ∘ (fun x : B p → (desc R).obj => indexRow v ∘ x) = decode v from rfl] at hr
  exact hr

end Peers

namespace Channels
variable {A D : Format} (S : Channels A D) (n : S.Levels → ℕ) (R : S.Levels → Format)

abbrev commands := Fmt.pi (fun i => .vec (n i) (Peers.desc (R i)))
abbrev peers := Fmt.pi (fun i => Perm (S.count i))

def readCommands (v : ∀ i, (R i).obj → B (S.count i)) (x : (S.commands n R).obj) : S.peers.obj :=
  fun i => Peers.decode (v i) (x i)

def commandsCost := ∑ i, 4 * (2 ^ Peers.height (n i) (S.count i) (R i) *
  (100 + Peers.width (n i) (S.count i) (R i)) ^ 111)

theorem peer_commands {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (v : ∀ i, (R i).obj → B (S.count i)) (hu : 3 ≤ u) :
    Map F u L (S.commands n R) S.peers (S.readCommands n R v) (S.commandsCost n R) := by
  apply Map.family
  intro i
  obtain ⟨m, hm, hcost⟩ := Peers.cheap_decode F (n i) (R i) (v i)
  exact (Map.circuit hu hm).mono (Nat.mul_le_mul_left _ (by omega))

theorem commands_bound {t : ℕ} (hn : ∀ i, n i ≤ t) (hr : ∀ i, (R i).width ≤ t)
    (hc : ∀ i, S.count i ≤ t) :
    S.commandsCost n R ≤ Fintype.card S.Levels * (4 * (2 ^ t * (101 + 4 * t) ^ 111)) := by
  unfold commandsCost
  rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh : Peers.height (n i) (S.count i) (R i) ≤ t := max_le (hn i) (max_le (hc i) (hr i))
  have hw : 100 + Peers.width (n i) (S.count i) (R i) ≤ 101 + 4 * t := by
    have := hc i
    unfold Peers.width
    omega
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hh)
    (Nat.pow_le_pow_left hw _))

end Channels
end Unification.OmegaNetworks.Compression.Assembly
end

/-! Parallel indirect reads with different numbers of rows and queries. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Peers
open Coloring Intervals

variable (F : Type) [Field F] {a b n t : ℕ}

theorem bound_vec (R : Format) (hr : R.width ≤ t) (ha : a ≤ n) :
    (Format.vec a R).width ≤ 2 ^ n * (100 + t) ^ 1 :=
  (vec_bound a (hr.trans (Nat.le_add_left _ _))).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha))

theorem reindex (R : Format) (hr : R.width ≤ t) (ha : a ≤ n) (hb : b ≤ n) (f : B b → B a) :
    Cheap F n t (.vec a R) (.vec b R) (fun x => x ∘ f) 2 :=
  Cheap.project F (bound_vec R hr ha) (bound_vec R hr hb) (fun y => (f y.1, y.2)) (fun _ _ => rfl)

theorem read (R : Format) (hr : R.width ≤ t) (ha : a ≤ n) (hb : b ≤ n) (hn : n ≤ t) :
    Cheap F n t (.pair (.vec a R) (.vec b (.addr a))) (.vec b R) (fun u => u.1 ∘ u.2) 12 := by
  let A := Format.pair (.vec a R) (.vec b (.addr a))
  have hh : (Format.addr a).width ≤ t := by simpa using ha.trans hn
  have hw : A.width ≤ 2 ^ n * (100 + t) ^ 2 := by
    rw [show A.width = _ from Format.width_pair ..]
    refine (Nat.add_le_add (bound_vec R hr ha) (bound_vec _ hh hb)).trans ?_
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by ring_nf; omega)
  have x := Cheap.id F hw
  have table := x.fst.comp (reindex F R hr ha le_rfl (shrink a))
  have idx := x.snd.comp (reindex F (.addr a) hh hb le_rfl (shrink b))
  have resize := Cheap.map (h := n) _ (fun _ => cheap_shrink F (ha.trans hn) hn)
  have fetch := (table.pair (idx.comp resize)).comp (Cheap.lookup F n t R hn hr)
  have out := fetch.comp (reindex F R hr le_rfl hb (extend hb))
  convert out.mono (d := 12) (by decide) using 1
  funext y i
  simp only [Function.comp_apply, id_eq, shrink_extend]
  have e (x : B a) : shrink n x = extend ha x :=
    Fin.ext (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) ha)))
  rw [e, shrink_extend]

end Unification.OmegaNetworks.Compression.Assembly.Peers
end

/-!
# Placing logical fragments in a packet buffer

A fragment specifies the contact, offset on the contact, length
and starting bank address. Group ranks determine the physical lane.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Fragments

open Coloring
variable {p w n t : ℕ}

abbrev Rank (w p : ℕ) := Format.pair (.addr w) (.addr p)
abbrev Entry (w p : ℕ) := Format.pair (.addr p) (Intervals.span w)
abbrev Item (w p : ℕ) := Format.pair (Rank w p) (Intervals.span w)
abbrev Input (w p n : ℕ) := Format.pair (.vec p (.addr w)) (.vec n (Entry w p))

def items (x : (Input w p n).obj) (i : B n) : (Item w p).obj :=
  (PackRank.lanes x.1 (x.2 i).1, (x.2 i).2)

private def shift (s : ℕ) (x : B t) := (fun y : B t => y + y)^[s] x

private theorem shift_val (s : ℕ) (x : B t) : (shift s x).val = (2 ^ s * x.val) % 2 ^ t := by
  induction s with
  | zero => simp [shift, Nat.mod_eq_of_lt x.isLt]
  | succ s ih =>
    rw [shift, Function.iterate_succ_apply', ← shift, Fin.val_add, ih, ← Nat.add_mod,
      pow_succ', mul_assoc, two_mul]

def adjust (s t : ℕ) (x : (Item w p).obj) : (Intervals.span t).obj :=
  (Intervals.shrink t x.2.1 + shift s (Intervals.shrink t x.1.2),
    if x.1.1.val = s then Intervals.shrink t x.2.2.1 else 0,
    Intervals.shrink t x.2.2.2)

def runs (s t : ℕ) (x : (Input w p n).obj) := adjust s t ∘ items x

theorem adjust_val (s t : ℕ) (x : (Item w p).obj) :
    (adjust s t x).1.val = (x.2.1.val + 2 ^ s * x.1.2.val) % 2 ^ t ∧
    (adjust s t x).2.1.val = (if x.1.1.val = s then x.2.2.1.val % 2 ^ t else 0) ∧
    (adjust s t x).2.2.val = x.2.2.2.val % 2 ^ t := by
  simp only [adjust, Fin.val_add, shift_val, Intervals.shrink]
  constructor
  · simp only [Nat.mul_mod_mod, ← Nat.add_mod]
  · split <;> simp

variable (F : Type) [Field F] {b s : ℕ}

private theorem cheap_shift (hs : s ≤ b) (ht : t ≤ b) :
    Cheap F 0 b (.addr t) (.addr t) (shift s) 6 := by
  have hi := Cheap.id F (show (Format.addr t).width ≤ 2 ^ 0 * (100 + b) ^ 1 by simp; omega)
  have hd := (hi.pair hi).comp (Intervals.cheap_add F ht)
  exact hd.iterate hs

private theorem cheap_adjust (hs : s ≤ b) (hh : 4 * w + p + t ≤ b) :
    Cheap F 0 b (Item w p) (Intervals.span t) (adjust s t) 24 := by
  have hw : w ≤ b := by omega
  have ht : t ≤ b := by omega
  have hp : p ≤ b := by omega
  have h : (Item w p).width ≤ 2 ^ 0 * (100 + b) ^ 1 := by
    simp [Item, Rank, Intervals.span]; omega
  have h' : (Format.addr t).width ≤ 2 ^ 0 * (100 + b) ^ 1 := by simp; omega
  have x := Cheap.id F h
  have same : Cheap F 0 b (Item w p) .bit (fun x => decide (x.1.1.val = s)) 7 := by
    by_cases he : s < 2 ^ w
    · have k := Cheap.const F h (show (Format.addr w).width ≤ 2 ^ 0 * (100 + b) ^ 1 by simp; omega) ⟨s, he⟩
      have a := (x.fst.fst.pair k).comp (cheap_eq F hw)
      convert a.mono (d := 7) (by decide) using 1
      funext i
      simp [Fin.ext_iff]
    · have k := Cheap.const F h (show Format.bit.width ≤ 2 ^ 0 * (100 + b) ^ 1 by simp; omega) false
      convert k.mono (d := 7) (by decide) using 1
      funext i
      simp only [decide_eq_false_iff_not]
      have := i.1.1.isLt
      omega
  have resize := Intervals.cheap_shrink F hw ht
  have lane := (x.fst.snd.comp (Intervals.cheap_shrink F hp ht)).comp (cheap_shift F hs ht)
  have start := ((x.snd.fst.comp resize).pair lane).comp (Intervals.cheap_add F ht)
  have len := (x.snd.snd.fst.comp resize).pair (Cheap.const F h h' 0)
  have size := (len.pair same).comp ((cheap_select F t).widen ht)
  have z := start.pair (size.pair (x.snd.snd.snd.comp resize))
  convert z.mono (d := 24) (by decide) using 1
  funext i
  simp only [adjust, Function.comp_apply, id_eq, decide_eq_true_eq]

theorem cheap (s t : ℕ) (hs : s ≤ b) (hb : n + 4 * w + 2 * p + t + 1 ≤ b) :
    Cheap F (max p n) b (Input w p n) (.vec n (Intervals.span t)) (runs s t) 118 := by
  have hr : (Rank w p).width ≤ b := by simp [Rank]; omega
  have he : (Entry w p).width ≤ b := by simp [Entry, Intervals.span]; omega
  have hv : (Intervals.span w).width ≤ b := by simp [Intervals.span]; omega
  have ha : (Input w p n).width ≤ 2 ^ max p n * (100 + b) ^ 2 := by
    rw [Format.width_pair]
    refine (Nat.add_le_add (Peers.bound_vec (t := b) (.addr w) (by simp; omega) (le_max_left p n))
      (Peers.bound_vec _ he (le_max_right p n))).trans ?_
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have x := Cheap.id F ha
  have rank := Peers.lift F ((PackRank.cheap_lanes F p w).widen (l := b) (by omega)) (le_max_left p n)
  have u := Cheap.id F (show (Entry w p).width ≤ 2 ^ 0 * (100 + b) ^ 1 by simp only [pow_zero, pow_one, one_mul]; omega)
  have key := Peers.lift F (Cheap.map (h := n) _ (fun _ => u.fst)) (le_max_right p n)
  have cost := Peers.lift F (Cheap.map (h := n) _ (fun _ => u.snd)) (le_max_right p n)
  have v := ((x.fst.comp rank).pair (x.snd.comp key)).comp
    (Peers.read F (Rank w p) hr (le_max_left p n) (le_max_right p n) (by omega))
  have get := (v.pair (x.snd.comp cost)).comp (Peers.zipper F n (le_max_right p n) _ _ (by nlinarith))
  have conv := Cheap.map (h := n) _ (fun _ => cheap_adjust (w := w) (p := p) (t := t) F hs (by omega))
  exact (get.comp (Peers.lift F conv (le_max_right p n))).mono (by decide)

end Unification.OmegaNetworks.Compression.Assembly.Fragments
end

/-! Translating a lane's local ordinal into its global packet address. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Bank.Links

open Coloring
variable {A D : Format} {P : Bank A D} {k d h p w : ℕ} (L : P.Links k d)
    (i : P.Level k d) (host : P.Slot ↪ B h) (hd : d ≤ 2 ^ p)

def descriptor (e : L.At i × Bool) : (Peers.desc (pairCode h p)).obj :=
  (true, P.codePort i host hd (L.location i e), P.codePort i host hd (L.location i (L.opposite i e)))

theorem index_descriptor (e : L.At i × Bool) :
    Peers.indexRow (P.portTable i host hd) (L.descriptor i host hd e) = L.peerRow i e := by
  exact Prod.ext rfl (Prod.ext (P.portTable_at i host hd _) (P.portTable_at i host hd _))

theorem codePort_of_fits (e : L.At i × Bool) (x : B p → B w)
    (he : L.FitsLengths (L.site i e).val hd x) :
    P.codePort i host hd (L.location i e) =
      (host (L.place (e.1.val, e.2)).1, (PackRank.lanes x ((L.place (e.1.val, e.2)).2.castLE hd)).2) :=
  Prod.ext rfl (Fin.ext (L.lanes_correct i e he).2.symm)

theorem decoded {t : ℕ} (x : B t → (Peers.desc (pairCode h p)).obj)
    (ok : ∀ j, (x j).1 = true → ∃ a, x j = L.descriptor i host hd a)
    (cover : ∀ a, ∃ j, x j = L.descriptor i host hd a) :
    Peers.decode (P.portTable i host hd) x = L.plan.control.2.1 i := by
  apply L.peers_correct
  · intro j h
    obtain ⟨a, ha⟩ := ok j h
    exact ⟨a, by rw [Function.comp_apply, ha, index_descriptor]⟩
  · intro a
    obtain ⟨j, hj⟩ := cover a
    exact ⟨j, by rw [Function.comp_apply, hj, index_descriptor]⟩

end Unification.OmegaNetworks.Compression.Assembly.Bank.Links
end

/-! # Uniform size allowance for a bank of controlled transfers -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly

open Coloring
open scoped Classical
variable {A D : Format}

theorem Channels.width (S : Channels A D) :
    S.control.width = (∑ i, 2 ^ S.localWidth i * S.localWidth i) +
      (∑ i, 2 ^ S.count i * S.count i) + D.width := by
  simp only [Channels.control, Format.width_pair, Fmt.width_pi, Format.width_vec, Format.width_addr,
    add_assoc]

private theorem Channels.budget (S : Channels A D) {T : ℕ} (hT : 0 < T)
    (v m : S.Levels → ℕ) (hi : ∀ i, (101 + S.localWidth i) ^ 8 ≤ T)
    (hv : ∀ i, S.count i + 1 ≤ v i) (hm : ∀ i, m i ≤ T * (2 ^ (S.count i) * v i)) :
    S.cost v m ≤ 20000 * T * (1 + A.width + D.width + (∑ i, 2 ^ S.localWidth i) + (∑ i, 2 ^ S.count i * v i)) := by
  let X := ∑ i, 2 ^ S.localWidth i
  let Y := ∑ i, 2 ^ S.count i * v i
  have hl : (∑ i, Channels.localCost (S.localWidth i)) ≤ T * X := by
    unfold X
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Channels.localCost, show 100 + (S.localWidth i + 1) = 101 + S.localWidth i by omega, mul_comm]
    exact Nat.mul_le_mul_right _ (hi i)
  have hg : (∑ i, Channels.globalCost (m i) (S.count i) (v i)) ≤ 201 * T * Y := by
    unfold Y
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold Channels.globalCost
    have hb := Nat.mul_le_mul_left (2 ^ S.count i) (hv i)
    have hh := Nat.le_mul_of_pos_left (2 ^ S.count i * v i) hT
    linarith only [hm i, hb, hh]
  have hw : S.control.width ≤ T * X + Y + D.width := by
    rw [S.width, show T * X = ∑ i, T * 2 ^ S.localWidth i from Finset.mul_sum ..]
    refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _
    · apply Finset.sum_le_sum
      intro i _
      rw [mul_comm]
      apply Nat.mul_le_mul_right
      exact le_trans (by omega : S.localWidth i ≤ 101 + S.localWidth i)
        ((Nat.le_pow (by decide)).trans (hi i))
    · exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (le_trans (by omega) (hv i))
  unfold cost
  rw [Format.width_pair]
  change 8 * (S.control.width + A.width + D.width + X + 1) + 36 * (16 + _ + _ + 32 * D.width) + 4 * D.width ≤
    20000 * T * (1 + A.width + D.width + X + Y)
  have ht (n : ℕ) : n ≤ T * n := Nat.le_mul_of_pos_left n hT
  linarith only [hw, hl, hg, ht A.width, ht D.width, ht X, ht Y, hT, Nat.zero_le X, Nat.zero_le Y,
    Nat.zero_le A.width, Nat.zero_le D.width]

namespace Bank

/-- Separate the cost of wide payloads from the allowance per
participating host. `v` is the threshold width for global permutations. -/
theorem realize {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (P : Bank A D) (k d n T v : ℕ)
    (hu : 3 ≤ u) (hk : ∀ i, P.depth i ≤ k) (hn : d * Fintype.card P.Slot < 2 ^ n)
    (hT : (102 + k) ^ 8 ≤ T) (hv : n + 1 ≤ v)
    (ht : ∀ j w, 1 ≤ j → j ≤ n → v ≤ w → ∃ s ≤ T * (2 ^ j * w), Radix.Tag F j w s) :
    let S := P.channels k d
    Kernel F u L (S.control.pair A) D (S.kernel F)
      (20000 * T * (1 + A.width + D.width + (k + 1) * (10 * P.capacity + 4 * d * Fintype.card P.Slot * v))) := by
  intro S
  let w := fun i : P.Level k d => 2 ^ i.1.val + v
  choose m hm ht using fun i => ht (P.count k d i) (w i) (P.count_range k d hn i).1
    (P.count_range k d hn i).2 (Nat.le_add_left v _)
  have hb := S.realize F (L := L) hu w m (fun _ => Nat.le_add_right _ _) ht
  refine hb.mono (le_trans (Channels.budget S (lt_of_lt_of_le (by positivity) hT) w m ?_ ?_ hm) ?_)
  · intro i
    apply le_trans _ hT
    apply Nat.pow_le_pow_left
    change 101 + (P.depth i.2.val + 1) ≤ 102 + k
    have := hk i.2.val
    omega
  · intro i
    exact ((Nat.add_le_add_right (P.count_range k d hn i).2 1).trans hv).trans (Nat.le_add_left _ _)
  apply Nat.mul_le_mul_left
  change 1 + A.width + D.width + (∑ i, 2 ^ P.localWidth k d i) +
    (∑ i, 2 ^ P.count k d i * (2 ^ i.1.val + v)) ≤ _
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith only [P.local_volume k d, P.packet_volume k d, Nat.mul_le_mul_right v (P.packet_count k d)]

end Bank
end Unification.OmegaNetworks.Compression.Assembly
end

/-! # Realizing a bounded number of payload contacts per host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly

open Coloring Transcript
open scoped Classical

def payloadBank (m V k m' V' k' : ℕ) : Bank (Fmt.payload m V k) (Fmt.payload m' V' k') where
  Slot := Slot (2 ^ m) V k ⊕ Slot (2 ^ m') V' k'
  depth := Sum.elim (fun s => s.1.val) (fun s => s.1.val)
  atBit
    | .inl s, i => .inl ⟨s, i⟩
    | .inr s, i => .inr ⟨s, i⟩

variable {m V k m' V' k' d : ℕ} {x : Payload m V k} {y : Payload m' V' k'}

namespace Payload

/-- Within a contact, positions at each end are listed in common
transmission order. Each bit belongs to at most one contact. -/
structure Traffic (x : Payload m V k) (y : Payload m' V' k') (d : ℕ) where
  E : Type
  src : E ↪ B m × Fin d
  dst : E ↪ B m' × Fin d
  length : E → ℕ
  send : ∀ i, Fin (length i) ↪ Fin (x.length (src i).1)
  get : ∀ i, Fin (length i) ↪ Fin (y.length (dst i).1)
  disjoint_send : ∀ e e' i j, (src e).1 = (src e').1 →
    (send e i).val = (send e' j).val → e = e' ∧ i.val = j.val
  disjoint_get : ∀ e e' i j, (dst e).1 = (dst e').1 →
    (get e i).val = (get e' j).val → e = e' ∧ i.val = j.val
  covers : ∀ j : y.Bit, ∃ e t, (⟨(dst e).1, get e t⟩ : y.Bit) = j

namespace Traffic
variable (p : Traffic x y d)

def source (e : p.E) (i : Fin (p.length e)) : x.Bit := ⟨(p.src e).1, p.send e i⟩
def target (e : p.E) (i : Fin (p.length e)) : y.Bit := ⟨(p.dst e).1, p.get e i⟩

private def place : p.E × Bool ↪ (payloadBank m V k m' V' k').Slot × Fin d where
  toFun
    | (e, false) => (.inl (x.seat.write (p.src e).1), (p.src e).2)
    | (e, true) => (.inr (y.seat.write (p.dst e).1), (p.dst e).2)
  inj' := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ h
    · have he := x.seat.injective (Sum.inl.inj (Prod.mk.inj h).1)
      exact Prod.ext (p.src.injective (Prod.ext he (Prod.mk.inj h).2)) rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · have he := y.seat.injective (Sum.inr.inj (Prod.mk.inj h).1)
      exact Prod.ext (p.dst.injective (Prod.ext he (Prod.mk.inj h).2)) rfl

def links : (payloadBank m V k m' V' k').Links (max k k') d where
  E := p.E
  place := p.place
  length := p.length
  pointer e b i := match b with
    | false => (p.send e i).castLE (x.fits _)
    | true => (p.get e i).castLE (y.fits _)
  small e b := by
    cases b
    · have he : p.length e ≤ x.length (p.src e).1 := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (p.send e)
      exact he.trans (x.fits _)
    · have he : p.length e ≤ y.length (p.dst e).1 := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (p.get e)
      exact he.trans (y.fits _)
  bounded e b := by
    cases b
    · exact (Nat.lt_succ_iff.mp (x.seat.write (p.src e).1).1.isLt).trans (le_max_left _ _)
    · exact (Nat.lt_succ_iff.mp (y.seat.write (p.dst e).1).1.isLt).trans (le_max_right _ _)
  distinct := by
    rintro ⟨e, _ | _⟩ ⟨e', _ | _⟩ i j hs ht
    · obtain ⟨he, hj⟩ := p.disjoint_send _ _ i j (x.seat.injective (Sum.inl.inj hs)) ht
      exact ⟨congrArg (fun z => (z, false)) he, hj⟩
    · cases hs
    · cases hs
    · obtain ⟨he, hj⟩ := p.disjoint_get _ _ i j (y.seat.injective (Sum.inr.inj hs)) ht
      exact ⟨congrArg (fun z => (z, true)) he, hj⟩
  pad i := decide (i ∉ Set.range y.wire)

theorem matches_iff (f : y.Bit → x.Bit) (h : ∀ e t, f (p.target e t) = p.source e t)
    (a : x.Bit → Bool) (b : (Fmt.payload m' V' k').obj) :
    p.links.Matches (x.store a) b ↔ b = y.store (a ∘ f) := by
  have he : p.links.Matches (x.store a) b ↔
      (∀ i ∉ Set.range y.wire, b i = false) ∧
      ∀ e i, x.store a (x.wire (p.source e i)) = b (y.wire (p.target e i)) := by
    unfold Bank.Links.Matches
    simp only [show ∀ i, p.links.pad i = true ↔ i ∉ Set.range y.wire from
      fun _ => decide_eq_true_iff]
    rfl
  rw [he]
  constructor
  · rintro ⟨hp, hb⟩
    refine y.store_unique _ _ ?_ hp
    intro i
    obtain ⟨e, t, ht⟩ := p.covers i
    change p.target e t = i at ht
    rw [← ht, ← hb, read_store, Function.comp_apply, h]
  · rintro rfl
    exact ⟨y.padding _, fun e t => by rw [read_store, read_store, Function.comp_apply, h]⟩

theorem kernel (F : Type) [Field F] (f : y.Bit → x.Bit)
    (h : ∀ e t, f (p.target e t) = p.source e t)
    (a : x.Bit → Bool) (b : (Fmt.payload m' V' k').obj) :
    ((payloadBank m V k m' V' k').channels (max k k') d).kernel F (p.links.plan.control, x.store a) b =
      if b = y.store (a ∘ f) then 1 else 0 := by
  simp only [Channels.kernel, p.links.carries, p.matches_iff f h]

end Traffic
end Payload
end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Ordering a contact by destination offset

Given an assignment of destinations to contacts, use their relative
ranks to index packets. The source list for the same packet uses
exactly this order. Source and destination positions do not overlap between contacts.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly

open Coloring
open scoped Classical

namespace Payload
variable {m V k m' V' k' d : ℕ} {x : Payload m V k} {y : Payload m' V' k'}

/-- One channel per contact at each host. -/
structure Contacts (f : y.Bit → x.Bit) (d : ℕ) where
  E : Type
  src : E ↪ B m × Fin d
  dst : E ↪ B m' × Fin d
  edge : y.Bit → E
  from_host : ∀ i, (f i).1 = (src (edge i)).1
  to_host : ∀ i, i.1 = (dst (edge i)).1
  no_repeat : Function.Injective f

namespace Contacts
variable {f : y.Bit → x.Bit} (M : Contacts f d)

abbrev Fiber (e : M.E) :=
  {i : Fin (y.length (M.dst e).1) // M.edge ⟨(M.dst e).1, i⟩ = e}

def ordinal (e : M.E) : Fin (Fintype.card (M.Fiber e)) ≃o M.Fiber e :=
  Fintype.orderIsoFinOfCardEq _ rfl

def receive (e : M.E) : Fin (Fintype.card (M.Fiber e)) ↪ Fin (y.length (M.dst e).1) :=
  (M.ordinal e).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

def atDest (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) : y.Bit :=
  ⟨(M.dst e).1, M.receive e t⟩

theorem edge_at (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) :
    M.edge (M.atDest e t) = e := (M.ordinal e t).2

theorem source_at (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) :
    (f (M.atDest e t)).1 = (M.src e).1 := by rw [M.from_host, M.edge_at]

private def atSource (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) :
    Fin (x.length (M.src e).1) :=
  (f (M.atDest e t)).2.cast (congrArg x.length (M.source_at e t))

private theorem source_eq (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) :
    f (M.atDest e t) = ⟨(M.src e).1, M.atSource e t⟩ := by
  refine Sigma.ext (M.source_at e t) ?_
  exact (Fin.heq_ext_iff (congrArg x.length (M.source_at e t))).mpr rfl

def send (e : M.E) : Fin (Fintype.card (M.Fiber e)) ↪ Fin (x.length (M.src e).1) where
  toFun := M.atSource e
  inj' i j h := by
    have he : f (M.atDest e i) = f (M.atDest e j) := by rw [M.source_eq, M.source_eq, h]
    have hi := M.no_repeat he
    exact (M.receive e).injective (eq_of_heq (Sigma.mk.inj hi).2)

private theorem dest_eq {e z : M.E} {i : Fin (Fintype.card (M.Fiber e))}
    {j : Fin (Fintype.card (M.Fiber z))} (h : M.atDest e i = M.atDest z j) :
    e = z ∧ i.val = j.val := by
  have hh := congrArg M.edge h
  rw [M.edge_at, M.edge_at] at hh
  subst z
  exact ⟨rfl, congrArg Fin.val ((M.receive e).injective (eq_of_heq (Sigma.mk.inj h).2))⟩

def traffic : Traffic x y d where
  E := M.E
  src := M.src
  dst := M.dst
  length e := Fintype.card (M.Fiber e)
  send := M.send
  get := M.receive
  disjoint_send e z i j hs ht := by
    apply M.dest_eq
    apply M.no_repeat
    rw [M.source_eq, M.source_eq]
    exact Sigma.ext hs ((Fin.heq_ext_iff (congrArg x.length hs)).mpr ht)
  disjoint_get e z i j hs ht := by
    apply M.dest_eq
    exact Sigma.ext hs ((Fin.heq_ext_iff (congrArg y.length hs)).mpr ht)
  covers j := by
    generalize he : M.edge j = e
    have hh := M.to_host j
    rw [he] at hh
    obtain ⟨a, b⟩ := j
    change a = (M.dst e).1 at hh
    subst a
    obtain ⟨i, hi⟩ := (M.ordinal e).surjective ⟨b, he⟩
    exact ⟨e, i, congrArg (fun u : M.Fiber e => (⟨(M.dst e).1, u.val⟩ : y.Bit)) hi⟩

theorem consistent (e : M.traffic.E) (t : Fin (M.traffic.length e)) :
    f (M.traffic.target e t) = M.traffic.source e t := M.source_eq _ _

end Contacts
end Payload

namespace Scheme
variable {F : Type} (S S' : Scheme F) {r : S.format.obj} {r' : S'.format.obj} {V k V' k' d : ℕ}
  (h : S.Fits r V k) (h' : S'.Fits r' V' k') (f : S'.exposed r' → S.exposed r)

def transfer := S.index r h ∘ f ∘ (S'.index r' h').symm

theorem transfer_kernel [Field F] (M : Payload.Contacts (S.transfer S' h h' f) d)
    (a : S.exposed r → Bool) (b : (Fmt.payload S'.m V' k').obj) :
    ((payloadBank S.m V k S'.m V' k').channels (max k k') d).kernel F
      (M.traffic.links.plan.control, S.store r h a) b = if b = S'.store r' h' (a ∘ f) then 1 else 0 := by
  unfold store
  rw [M.traffic.kernel F _ M.consistent]
  have he : (a ∘ (S.index r h).symm) ∘ S.transfer S' h h' f = (a ∘ f) ∘ (S'.index r' h').symm := by
    funext i
    simp [transfer]
  rw [he]

end Scheme
end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Logical endpoint addresses

An address contains the side, dyadic host level, ordinal in that
level and ordinal of the contact at its packet level. Both directions
of a contact are generated from a single forward peer index.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.PeerLayout
open Coloring
open scoped Classical

variable {m m' V V' k k' d p w : ℕ}

abbrev lengths (m p w : ℕ) := Format.pair (.vec m (.addr w)) (.vec m (.vec p (.addr w)))
abbrev input (m m' p w : ℕ) := Format.pair (.pair (lengths m p w) (lengths m' p w))
  (.vec (m + p) (.addr (m' + p)))

abbrev hostFmt (a b : ℕ) := Format.pair .bit (.pair (.addr b) (.addr a))
abbrev keyFmt (a b p : ℕ) := Bank.pairCode (hostFmt a b).width p
abbrev bits (k k' : ℕ) := Nat.clog 2 (max k k' + 1)

def hostCode (a b : ℕ) (side : Bool) (v : B w × B m) : B (hostFmt a b).width :=
  (hostFmt a b).serial (side, Intervals.shrink b v.1, Intervals.shrink a v.2)

def address (a b : ℕ) (side : Bool) (x : (lengths m p w).obj) (i : B (m + p)) :
    (keyFmt a b p).obj :=
  let h := Match.rowIndex m p i
  (hostCode a b side (PackRank.assign x.1 h.1), (PackRank.lanes (x.2 h.1) h.2).2)

def enabled (l : ℕ) (v : B w) := decide (0 < v.val ∧ Nat.clog 2 v.val = l)

def active (l : ℕ) (x : (lengths m p w).obj) (i : B (m + p)) :=
  enabled l (x.2 (Match.rowIndex m p i).1 (Match.rowIndex m p i).2)

def rows (a b l : ℕ) (x : (input m m' p w).obj) (j : B (m + p + 1)) :
    (Peers.desc (keyFmt a b p)).obj :=
  let i := Match.rowIndex (m + p) 1 j
  let L := address a b false x.1.1 i.1
  let R := address a b true x.1.2 (x.2 i.1)
  (active l x.1.1 i.1, if i.2 = 0 then (L, R) else (R, L))

def slotCode (a b : ℕ) (side : Bool) (u : Transcript.Slot (2 ^ m) V k) : B (hostFmt a b).width :=
  (hostFmt a b).serial (side, Fin.ofNat (2 ^ b) u.1.val, Fin.ofNat (2 ^ a) u.2.val)

private theorem slotCode_inj (a b : ℕ) (side : Bool) (hm : m ≤ a) (hk : k < 2 ^ b) :
    Function.Injective (slotCode (m := m) (V := V) (k := k) a b side) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ he
  have h := (Prod.mk.inj ((hostFmt a b).serial.injective he)).2
  have hi : i.val < 2 ^ b := (Nat.le_of_lt_succ i.isLt).trans_lt hk
  have hj : j.val < 2 ^ b := (Nat.le_of_lt_succ j.isLt).trans_lt hk
  have hij : i = j := by
    apply Fin.ext
    have hv := congrArg (fun z => z.1.val) h
    change i.val % 2 ^ b = j.val % 2 ^ b at hv
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
  subst j
  have hr : Transcript.seats (2 ^ m) V i.val ≤ 2 ^ a :=
    (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) hm)
  have hst : s = t := by
    apply Fin.ext
    have hv := congrArg (fun z => z.2.val) h
    change s.val % 2 ^ a = t.val % 2 ^ a at hv
    rwa [Nat.mod_eq_of_lt (s.isLt.trans_le hr), Nat.mod_eq_of_lt (t.isLt.trans_le hr)] at hv
  rw [hst]

def host (m V k m' V' k' : ℕ) :
    (payloadBank m V k m' V' k').Slot ↪ B (hostFmt (max m m') (bits k k')).width where
  toFun := Sum.elim (slotCode _ _ false) (slotCode _ _ true)
  inj' := by
    have h : max k k' < 2 ^ bits k k' := Nat.le_pow_clog (by decide : 1 < 2) (max k k' + 1)
    rintro (s|s) (t|t) he
    · exact congrArg Sum.inl (slotCode_inj _ _ _ (le_max_left _ _) ((le_max_left _ _).trans_lt h) he)
    · exact Bool.false_ne_true (Prod.mk.inj ((hostFmt _ _).serial.injective he)).1 |>.elim
    · exact Bool.false_ne_true (Prod.mk.inj ((hostFmt _ _).serial.injective he.symm)).1 |>.elim
    · exact congrArg Sum.inr (slotCode_inj _ _ _ (le_max_right _ _) ((le_max_right _ _).trans_lt h) he)

theorem assigned_slot (a b : ℕ) (side : Bool) (v : Payload m V k) (x : B m → B w)
    (h : ∀ i, (x i).val = v.length i) (i : B m) :
    hostCode a b side (PackRank.assign x i) = slotCode a b side (v.seat.write i) := by
  obtain ⟨h₁, h₂⟩ := PackRank.correct v x h i
  unfold hostCode slotCode
  exact congrArg _ (Prod.ext rfl (Prod.ext (Fin.ext (congrArg (· % 2 ^ b) h₁)) (Fin.ext (congrArg (· % 2 ^ a) h₂))))

def post (hd : d ≤ 2 ^ p) (e : B m × Fin d) := (Match.rowIndex m p).symm (e.1, e.2.castLE hd)

variable {x : Payload m V k} {y : Payload m' V' k'} (L : Payload.Traffic x y d) (hd : d ≤ 2 ^ p)

structure Fits (v : (input m m' p w).obj) : Prop where
  from_size : ∀ i, (v.1.1.1 i).val = x.length i
  to_size : ∀ i, (v.1.2.1 i).val = y.length i
  send : ∀ e, (v.1.1.2 (L.src e).1 ((L.src e).2.castLE hd)).val = L.length e
  receive : ∀ e, (v.1.2.2 (L.dst e).1 ((L.dst e).2.castLE hd)).val = L.length e
  all_send : ∀ i j, 0 < (v.1.1.2 i j).val → ∃ e, (L.src e).1 = i ∧ (L.src e).2.castLE hd = j
  all_receive : ∀ i j, 0 < (v.1.2.2 i j).val → ∃ e, (L.dst e).1 = i ∧ (L.dst e).2.castLE hd = j
  peer : ∀ e, 0 < L.length e → v.2 (post hd (L.src e)) = post hd (L.dst e)

abbrev P (m V k m' V' k' : ℕ) := payloadBank m V k m' V' k'
abbrev S (m V k m' V' k' d : ℕ) := (P m V k m' V' k').channels (max k k') d

def control (hd : d ≤ 2 ^ p) (v : (input m m' p w).obj) : (S m V k m' V' k' d).peers.obj :=
  fun i => Peers.decode ((P m V k m' V' k').portTable i (host _ _ _ _ _ _) hd)
    (rows (max m m') (bits k k') i.1.val v)

end Unification.OmegaNetworks.Compression.Assembly.PeerLayout
end

/-! Local addresses and activity flags in parallel at every host and contact. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.PeerLayout

open Coloring
variable (F : Type) [Field F] {p m w a b t : ℕ}

private theorem cheap_host (side : Bool) (ht : m + w + a + b + 1 ≤ t) :
    Cheap F 0 t (.pair (.addr w) (.addr m)) (.addr (hostFmt a b).width)
      (hostCode a b side) 10 := by
  let X := Format.pair (.addr w) (.addr m)
  have hw : X.width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp [X]; omega
  have x := Cheap.id F hw
  have first := x.fst.comp (Intervals.cheap_shrink F (show w ≤ t by omega) (show b ≤ t by omega))
  have second := x.snd.comp (Intervals.cheap_shrink F (show m ≤ t by omega) (show a ≤ t by omega))
  have flag := Cheap.const F hw (show Format.bit.width ≤ 2 ^ 0 * (100 + t) ^ 1 by simp; omega) side
  let V := hostFmt a b
  have hV : V.width ≤ t := by simp [V, hostFmt]; omega
  have hserial : Cheap F 0 t V (.addr V.width) V.serial 5 := by
    have hi : V.width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
    have hj : (Format.addr V.width).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
    have input := Cheap.project F hi (Intervals.vec_bound 0 (show V.width ≤ 100 + t by omega))
      (f := fun (x : V.obj) (_ : B 0) => x) (fun i => i.2) (fun _ _ => rfl)
    have output := Cheap.project F (A := Column 0 V.width) (D := .addr V.width) (column_width 0 hV) hj (f := fun x => x 0)
      (fun i => (0, i)) (fun _ _ => rfl)
    exact ((input.comp (cheap_keys V F 0 hV)).comp output).mono (by decide)
  exact ((flag.pair (first.pair second)).comp hserial).mono (by decide)

private theorem cheap_enabled (l : ℕ) (hw : w ≤ t) :
    Cheap F 0 t (.addr w) .bit (enabled l) 24 := by
  have ha : (Format.addr w).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
  have hc : Format.bit.width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
  by_cases h : l < 2 ^ w
  · let c : B w := ⟨l, h⟩
    have hp := ((Cheap.const F ha ha 0).pair (Cheap.id F ha)).comp (Intervals.cheap_compare F hw)
    have he := (((PackRank.cheap_code F w).widen hw).pair (Cheap.const F ha ha c)).comp (cheap_eq F hw)
    have hand : Cheap F 0 t (.pair .bit .bit) .bit (fun z => z.1 && z.2) 2 := by
      refine ⟨_, small (by simp) _, ?_⟩
      simp; ring_nf; omega
    convert ((hp.pair he).comp hand).mono (d := 24) (by decide) using 1
    funext x
    simp [enabled, c, PackRank.code, Fin.ext_iff]
  · convert (Cheap.const F ha hc false).mono (d := 24) (by decide) using 1
    funext x
    have he : Nat.clog 2 x.val ≠ l := ne_of_lt ((PackRank.code x).isLt.trans_le (le_of_not_gt h))
    simp [enabled, he]

theorem lengths_bound (h : w ≤ t) : (lengths m p w).width ≤ 2 ^ (m + p) * (100 + t) ^ 2 := by
  simp only [lengths, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_add, mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 2 ^ p * (w + w) := by rw [mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
    _ ≤ 2 ^ p * (100 + t) ^ 2 := Nat.mul_le_mul_left _ (by ring_nf; omega)

theorem cheap_active (l : ℕ) (h : w ≤ t) :
    Cheap F (m + p) t (lengths m p w) (.vec (m + p) .bit) (active l) 28 := by
  have ha := lengths_bound (m := m) (p := p) h
  have hw : (Column (m + p) w).width ≤ 2 ^ (m + p) * (100 + t) ^ 2 := by
    simp only [Column, Format.width_vec, Format.width_addr]
    exact Nat.mul_le_mul_left _ (by ring_nf; omega)
  have get := Cheap.project F (A := lengths m p w) (D := Column (m + p) w) ha hw
    (f := fun x i => x.2 (Match.rowIndex m p i).1 (Match.rowIndex m p i).2)
    (fun z => .inr ((Match.rowIndex m p z.1).1, (Match.rowIndex m p z.1).2, z.2)) (fun _ _ => rfl)
  exact (get.comp (Cheap.map _ (fun _ : B (m + p) => cheap_enabled F l h))).mono (by decide)

theorem cheap_address (side : Bool) (ht : m + p + w + a + b + 1 ≤ t) :
    Cheap F (m + p) t (lengths m p w) (.vec (m + p) (keyFmt a b p)) (address a b side) 120 := by
  have x := Cheap.id F (lengths_bound (m := m) (p := p) (show w ≤ t by omega))
  have name := ((PackRank.cheap F m w).widen (show m + w ≤ t by omega)).comp
    (Cheap.map _ (fun _ : B m => cheap_host F side (show m + w + a + b + 1 ≤ t by omega)))
  have host := x.fst.comp (Peers.lift F name (by omega : m ≤ m + p))
  have hw : (hostFmt a b).width ≤ t := by simp [hostFmt]; omega
  have ha : (Column m (hostFmt a b).width).width ≤ 2 ^ (m + p) * (100 + t) ^ 1 :=
    (column_width _ hw).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have spread := Cheap.project F (A := Column m (hostFmt a b).width) (D := Column (m + p) (hostFmt a b).width) ha (column_width (m + p) hw)
    (f := fun x i => x (Match.rowIndex m p i).1) (fun z => ((Match.rowIndex m p z.1).1, z.2))
    (fun _ _ => rfl)
  let K := Format.vec m (.vec p (.pair (.addr w) (.addr p)))
  have ranks : Cheap F (m + p) t (.vec m (.vec p (.addr w))) K (fun x i => PackRank.lanes (x i)) 110 := by
    obtain ⟨l, hl, hb⟩ := (PackRank.cheap_lanes F p w).widen (show p + w ≤ t by omega)
    refine ⟨_, Circuit.map (A := .vec p (.addr w)) (D := .vec p (.pair (.addr w) (.addr p))) (fun _ : B m => PackRank.lanes) (fun _ => hl), ?_⟩
    simpa only [K, Format.width_vec, ← mul_add, pow_add, mul_assoc] using Nat.mul_le_mul_left (2 ^ m) hb
  have hK : K.width ≤ 2 ^ (m + p) * (100 + t) ^ 1 := by
    simp only [K, Format.width_vec, Format.width_pair, Format.width_addr, ← mul_assoc, ← pow_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have lane := Cheap.project F (A := K) (D := Column (m + p) p) hK (column_width (m + p) (show p ≤ t by omega))
    (f := fun x i => (x (Match.rowIndex m p i).1 (Match.rowIndex m p i).2).2)
    (fun z => ((Match.rowIndex m p z.1).1, (Match.rowIndex m p z.1).2, .inr z.2)) (fun _ _ => rfl)
  exact ((host.comp spread).pair ((x.snd.comp ranks).comp lane)).zip.mono (by decide)

end Unification.OmegaNetworks.Compression.Assembly.PeerLayout
end

section
/-! # Exclusive prefix sums of modular addresses -/

namespace Unification.OmegaNetworks.Compression.BatchDescent

open Coloring Control

private def step (a : ℕ) (x : Val (.pair (word a) (word a))) :=
  (index a).symm (index a x.1 + index a x.2)

private theorem step_net (F : Type) [Field F] (a : ℕ) :
    DNet F (.pair (word a) (word a)) (word a) (step a) (10000 * (1 + a)) := by
  have k := numeric_add F a (.pair (word a) (word a)) (word a) (.refl _) (.refl _)
  convert k using 1
  funext x
  change step a x = (bits (word a)).symm ((Format.addr a).code
    (let p := (Format.pair (.addr a) (.addr a)).code.symm (bits (.pair (word a) (word a)) x); p.1 + p.2))
  rw [decode_pair]
  apply (bits _).injective
  rw [Equiv.apply_symm_apply, ← code_addr]
  simp [step]

private def scan (a : ℕ) :
    (n : ℕ) → Val (.pair (word a) (copies (word a) n)) → Val (copies (word a) n)
  | 0, _ => ()
  | n + 1, x => (x.1, scan a n (step a (x.1, x.2.1), x.2.2))

private theorem scan_net (F : Type) [Field F] (a n : ℕ) :
    DNet F (.pair (word a) (copies (word a) n)) (copies (word a) n)
      (scan a n) (a + 20000 * n * (1 + a)) := by
  induction n with
  | zero =>
    exact (DNet.discard F _).mono (by simp [wd])
  | succ n ih =>
    have k := (DNet.fst F (word a) (word a)).pair (step_net F a)
    refine ((k.plug ih).pre (.assoc' _ _ _)).mono ?_
    simp only [wd, wd_word]
    ring_nf
    omega

private theorem layout_scan (a n : ℕ) :
    ∃ L : Layout (word a) (copies (word a) n) (Fin n), ∀ u x j,
      index a (L.read (scan a n (u, x)) j) =
        index a u + ∑ i ∈ Finset.univ.filter (· < j), index a (L.read x i) := by
  induction n with
  | zero => exact ⟨⟨Equiv.equivEmpty _⟩, fun _ _ j => j.elim0⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    let M : Layout (word a) (copies (word a) (n + 1)) (Fin (n + 1)) :=
      ⟨((finSuccEquiv n).prodCongr (.refl _)).trans
        (optionProdEquiv.trans ((Equiv.refl _).sumCongr L.positions))⟩
    have h0 (x : Val (copies (word a) (n + 1))) : M.read x 0 = x.1 := by
      unfold Layout.read
      simp [M, bits]
    have hs (x : Val (copies (word a) (n + 1))) (i : Fin n) :
        M.read x i.succ = L.read x.2 i := by
      unfold Layout.read
      simp [M, bits]
    refine ⟨M, fun u x j => ?_⟩
    induction j using Fin.cases with
    | zero => simp [scan, h0]
    | succ i =>
      rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp [scan, h0, hs, hL, step, Finset.sum_filter, add_assoc]

/-- Output the incoming accumulator at every position, then add the
current record modulo the address-space size. -/
theorem prefix_sum (F : Type) [Field F] (h a : ℕ) :
    Circuit F (.vec h (.addr a)) (.vec h (.addr a))
      (fun x j => ∑ i ∈ Finset.univ.filter (· < j), x i) (100000 * 2 ^ h * (1 + a)) := by
  let n := 2 ^ h
  let z := (index a).symm 0
  obtain ⟨L, hL⟩ := layout_scan a n
  have init := ((Lookup.const_net F (word a) z).par (DNet.id F (copies (word a) n))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  have net := init.comp (scan_net F a n)
  refine Circuit.of_dnet L.positions L.positions (net.mono ?_) ?_
  · simp only [wd_word, wd_copies]
    have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
    change _ ≤ 100000 * n * (1 + a)
    nlinarith only [Nat.mul_le_mul_right a hn]
  · intro x
    funext ⟨i, k⟩
    have he := hL z x i
    rw [show index a z = 0 from (index a).apply_symm_apply _, zero_add] at he
    let y := scan a n (z, x)
    have hb := congrFun (code_addr a (L.read y i)) k
    rw [he] at hb
    unfold Layout.read at hb
    rw [Equiv.apply_symm_apply] at hb
    exact hb.symm

end Unification.OmegaNetworks.Compression.BatchDescent
end

/-!
# Joining a controller to its data path

The controller may have a weighted sum of possible outputs. Contract
only its command block against the transfer operation. New metadata
and transferred payload remain available for the next stage.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Kernel

open Coloring
open scoped Classical
variable {F : Type} [Field F] {u m n : ℕ} {L : Set (Table F)}
  {X Y C A B : Format}

/-- Feed the command block across, without copying either payload. -/
theorem with_channels [Fintype C.obj] {f : X.obj → (Y.pair C).obj → F}
    {g : (C.pair A).obj → B.obj → F} (hf : Kernel F u L X (.pair Y C) f n)
    (hg : Kernel F u L (.pair C A) B g m) :
    Kernel F u L (.pair X A) (.pair Y B)
      (fun x y => ∑ t, f x.1 (y.1, t) * g (t, x.2) y.2) (n + m) := by
  let a := word A.width
  let b := word B.width
  let c := word C.width
  let x := word X.width
  let y := word Y.width
  obtain ⟨s, hs, hf⟩ := hf x (.pair y c) (names X) ((names Y).sumCongr (names C))
  obtain ⟨t, ht, hg⟩ := hg (.pair c a) b ((names C).sumCongr (names A)) (names B)
  let pre := (Rewire.assoc x a c).comp ((Rewire.id x).par (Rewire.swap a c))
  let post := ((Rewire.assoc y b c).comp ((Rewire.id y).par (Rewire.swap b c))).comp
    (Rewire.assoc' y c b)
  have h := (((hf.par hg).pre pre).post post).trace
  apply of_layout (a := .pair x a) (b := .pair y b) ((names X).sumCongr (names A))
    ((names Y).sumCongr (names B))
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  convert h using 1
  funext i j
  exact ((view C (names C)).sum_comp (fun w =>
    f (view X (names X) i.1) (view Y (names Y) j.1, w) *
      g (w, view A (names A) i.2) (view B (names B) j.2))).symm

end Unification.OmegaNetworks.Compression.Assembly.Kernel
end

/-!
# Computing loads from local span widths

No exterior bit identifier or global neighbor name enters a count.
The two ends of a loop both contribute to the internal degree.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Packing
open scoped Classical

variable {F T : Type} {m d k e : ℕ}

def Pattern.volume (P : Pattern F d k e) (inside : Bool) :=
  ∑ i, if (P.peer 0 i).isSome = inside then P.width 0 i else 0

namespace Scheme
variable (S : Scheme F) (r : S.format.obj)

private theorem by_span (v : B S.m) (c : B S.h) (inside : Bool) :
    ∑ q : S.Pin r, (if q.1.1 = (v, c, 0) ∧ (S.peer r q.1).isSome = inside then 1 else 0) =
      (S.decode ((r v).2 c)).volume inside := by
  change (∑ q : Σ p : S.Span, Fin (S.width r p), _) = _
  rw [Fintype.sum_sigma]
  change (∑ p : S.Span, ∑ _ : Fin (S.width r p),
    if p.1 = (v, c, 0) ∧ (S.peer r p).isSome = inside then (1 : ℕ) else 0) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single ((v, c, 0) : S.Vtx)]
  · unfold Pattern.volume
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [peer, Option.isSome_map, true_and]
    rfl
  · intro i hi
    simp [hi]

namespace Posting
variable [Field F] {S r} {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {G : HostNet F L h u} (p : S.Posting r G) (v : G.V × Cell h)

def atBlock := S.decode ((r (p.host v.1)).2 (p.block v.2))

private theorem end_at (t : G.diagram.End) :
    (p.toSeating.ends t).1.1 = (p.host v.1, p.block v.2, 0) ↔ G.units.place (G.diagram.station t) = v := by
  obtain ⟨⟨w, i⟩, rfl⟩ := G.diagram.portEquiv.surjective t
  rw [p.toSeating.ends_at, Diagram.station_port]
  change p.vertex w = _ ↔ _
  rw [p.vertex_eq]
  simp only [Prod.mk.injEq, p.host.injective.eq_iff, p.block.injective.eq_iff, and_true]
  exact Prod.ext_iff.symm

private theorem tabs (i : G.diagram.E) :
    (S.peer r (p.toSeating.ends (.inl (.inr i))).1).isSome = true ∧
    (S.peer r (p.toSeating.ends (.inr (.inr i))).1).isSome = true := by
  rw [(p.internal i).1, (p.proper _ _ (p.internal i).1).1]
  exact ⟨rfl, rfl⟩

theorem internal_volume : (p.atBlock v).volume true = degree G.pair v * u := by
  unfold atBlock
  rw [← S.by_span r, ← p.toSeating.ends.sum_comp]
  simp only [Fintype.sum_sum_type, p.input, p.output, (p.tabs _).1, (p.tabs _).2, Option.isSome_none,
    Bool.false_eq_true, and_false, ite_false, Finset.sum_const_zero, zero_add, and_true, p.end_at]
  rw [← degree_bundle G.pair u v, degree_sum, ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv G.units.bits _ _ fun i => ?_
  change (if G.units.place (G.diagram.source i) = v then 1 else 0) +
    (if G.units.place (G.diagram.target i) = v then 1 else 0) = _
  rw [G.units.left, G.units.right]
  unfold arityCost HostNet.pair
  congr

theorem exterior_volume : (p.atBlock v).volume false = G.tetherLoad v := by
  unfold atBlock
  rw [← S.by_span r, ← p.toSeating.ends.sum_comp]
  simp only [Fintype.sum_sum_type, p.input, p.output, (p.tabs _).1, (p.tabs _).2, Option.isSome_none,
    Bool.true_eq_false, and_false, ite_false, Finset.sum_const_zero, add_zero, and_true, p.end_at]
  unfold HostNet.tetherLoad Packing.exterior
  simp only [Fintype.card_subtype, Finset.card_filter]
  congr

end Posting
end Scheme
end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# A weighted scalar-withdrawal stage

One common short table is used at every occurrence. Physical labels,
the supplemental record, and all external bits pass through unchanged.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {I : Type v} {u n : ℕ} {L : Set (Table F)}

theorem Transforms.of_action {X Y : Snapshot.{v} F x y} (q : X.state → Y.state)
    (c : X.state → F) (f : X.port.obj → Y.port.obj) (w : X.port.obj → F)
    (h : Action F u L X.port Y.port f w n)
    (he : ∀ i a b, X.eval i a b = c i * Y.eval (q i) a b)
    (hf : ∀ i a b, f (X.encode i a b) = Y.encode (q i) a b)
    (hw : ∀ i a b, w (X.encode i a b) = c i) : Transforms F u L X Y n := by
  refine ⟨_, h, fun i => ⟨Unit, inferInstance, fun _ => q i, fun _ => c i, ?_, ?_⟩⟩
  · intro a b
    simp only [he, Fintype.sum_unique]
  · intro a b t
    simp only [hf, hw, Fintype.sum_unique]

namespace Encoding
variable {G : I → Diagram F x y} (E : Encoding G)

abbrev sweep : Encoding (fun i => (G i).sweep) :=
  { E with scheme := E.scheme.sweep, presents := fun i => (E.presents i).sweep }

def sweepTable := weightTable (A := .addr E.scheme.ℓ) (D := .addr E.scheme.ℓ) id E.scheme.scalar

def sweepCost := updateCost E.scheme.m E.scheme.d E.scheme.h (.addr E.scheme.ℓ) (.addr E.scheme.ℓ) +
  4 * E.extra.width + 4 * E.payload.width

theorem sweep_stage (hu : 3 ≤ u) (hw : 2 * E.scheme.ℓ ≤ u) (hl : E.sweepTable ∈ L) :
    Transforms F u L E.snapshot E.sweep.snapshot E.sweepCost := by
  let A := Format.addr E.scheme.ℓ
  have h := update (m := E.scheme.m) (d := E.scheme.d) (h := E.scheme.h)
    (A := A) (D := A) id E.scheme.scalar hu (by simpa [A, two_mul] using hw) hl
  have keep (X : Format) := Action.of_map (Map.circuit (L := L) hu (Circuit.id F X))
  have k := (h.par (keep E.extra)).par (keep E.payload)
  simp only [mul_one] at k
  refine Transforms.of_action (X := E.snapshot) (Y := E.sweep.snapshot) (fun i => i)
    (fun i => Fmt.weight E.scheme.scalar (E.rows i)) _ _ k ?_ ?_ ?_
  · exact fun i a b => (E.presents i).sweep_eval a b
  · intro i a b
    rfl
  · exact fun _ _ _ => rfl

end Encoding
end Unification.OmegaNetworks.Compression.Assembly
end

/-! # A cut through a bundle exposes its full width -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {x y : Wire}
  {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G) (live : B S.m → Bool)
  (hl : ∀ v, live (p.vertex v).1 = true ↔ ¬Z.frozen v)

theorem freeze_borderWidth {u : ℕ} (hw : p.Uniform u) (j : (p.freeze Z live hl).BorderSpan) :
    (p.freeze Z live hl).borderWidth j = u := by
  let q := p.freeze Z live hl
  let b : q.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
  let i := q.exteriorBits b
  have ht : S.width r (p.toSeating.ends (fullEnd Z (boundaryEnd Z.core i))).1 = u := by
    cases i with
    | inl t => exact p.wirePin_width hw (Z.input t).val false
    | inr t => exact p.wirePin_width hw (Z.output t).val true
  have he : (p.toSeating.ends (fullEnd Z (boundaryEnd Z.core i))).1 = (q.vertex j.val.1, j.val.2) :=
    (p.span_full Z live hl _).symm.trans (congrArg Sigma.fst (q.border_pin b))
  rw [he] at ht
  unfold borderWidth
  have ha : live ((p.freeze Z live hl).vertex j.val.1).1 = true := (hl _).mpr j.val.1.property
  rw [S.width_cut, ite_eq_left ha]
  exact ht

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
end

/-!
# Payload and header costs

The field extension is used for station weights. A tagged permutation
over the ground field already gives the required graph over the extension.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly

open Coloring Transcript
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem tag_map {j v m : ℕ} (ht : Radix.Tag F j v m) : Radix.Tag K j v m := by
  unfold Radix.Tag Tagged.tag Tagged.permuted at ht ⊢
  simpa only [apply_ite (algebraMap F K), map_one, map_zero] using ht.map (algebraMap F K)

theorem wide_cost (h : Radix.WideTag F) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n j v : ℕ, 1 ≤ j → j ≤ n → n ^ A ≤ v →
      ∃ m ≤ ⌈C * (n : ℝ) ^ ζ⌉₊*(2 ^ j * v), Radix.Tag F j v m := by
  obtain ⟨A, _, C, ht⟩ := h ζ hζ
  refine ⟨A, max C 0, le_max_right _ _, fun n j v hj hle hv => ?_⟩
  obtain ⟨m, hm, hb⟩ := ht j v hj ((Nat.pow_le_pow_left hle _).trans hv)
  refine ⟨m, ?_, hm⟩
  have h' : (m : ℝ) ≤ ⌈max C 0 * (n : ℝ) ^ ζ⌉₊ * ((2 : ℝ) ^ j * v) := by
    calc
      _ ≤ (C * (j : ℝ) ^ ζ) * ((2 : ℝ) ^ j * v) := by linarith only [hb]
      _ ≤ (max C 0 * (n : ℝ) ^ ζ) * ((2 : ℝ) ^ j * v) := by gcongr; exact le_max_left _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast h'

variable (m V k m' V' k' d : ℕ)

abbrev payloadChannels := (payloadBank m V k m' V' k').channels (max k k') d

theorem bank_capacity : (payloadBank m V k m' V' k').capacity =
    (Fmt.payload m V k).width + (Fmt.payload m' V' k').width := by
  unfold Bank.capacity payloadBank
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fmt.payload, Format.width, Fintype.card_sigma, Fintype.card_fin]
  rfl

theorem bank_slots : Fintype.card (payloadBank m V k m' V' k').Slot ≤
    (max k k' + 1) * (2 ^ m + 2 ^ m') := by
  change Fintype.card (Slot (2 ^ m) V k ⊕ Slot (2 ^ m') V' k') ≤ _
  rw [Fintype.card_sum, mul_add]
  refine Nat.add_le_add ((Transcript.card_slots ..).trans ?_) ((Transcript.card_slots ..).trans ?_)
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_max_left _ _) _)
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_max_right _ _) _)

private theorem budget {q a b H V d T v : ℕ} (ha : a ≤ 2 * (q + 1) * V) (hb : b ≤ (q + 1) * H) :
    20000 * T * (1 + a + (q + 1) * (10 * a + 4 * d * b * v)) ≤ 500000 * T * (q + 1) ^ 2 * (1 + V + d * H * v) := by
  calc
    _ ≤ 20000 * T * (1 + 2 * (q + 1) * V + (q + 1) * (10 * (2 * (q + 1) * V) + 4 * d * ((q + 1) * H) * v)) := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem payload_kernel {L : Set (Table K)} {u H W A : ℕ}
    (hu : 3 ≤ u) (hn : d * ((max k k' + 1) * (2 ^ m + 2 ^ m')) < 2 ^ H)
    (ht : ∀ j v, 1 ≤ j → j ≤ H → H ^ A ≤ v → ∃ s ≤ W * (2 ^ j * v), Radix.Tag F j v s) :
    let S := payloadChannels m V k m' V' k' d
    let ℓ := max k k'
    Kernel K u L (S.control.pair (Fmt.payload m V k)) (Fmt.payload m' V' k') (S.kernel K)
      (500000 * ((102 + ℓ) ^ 8 + W) * (ℓ + 1) ^ 2 * (1 + (V + V') + d * (2 ^ m + 2 ^ m') * (H ^ A + H + 1))) := by
  intro S ℓ
  let P := payloadBank m V k m' V' k'
  let T := (102 + ℓ) ^ 8 + W
  let v := H ^ A + H + 1
  have hdepth (i : P.Slot) : P.depth i ≤ ℓ := by
    rcases i with i | i
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_left _ _)
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_right _ _)
  have hs := bank_slots m V k m' V' k'
  have hw := P.realize (F := K) (L := L) ℓ d H T v hu hdepth
    ((Nat.mul_le_mul_left d hs).trans_lt hn)
    (Nat.le_add_right _ _) (by unfold v; omega) (by
      intro a b ha hb hbig
      obtain ⟨t, he, ht⟩ := ht a b ha hb (le_trans (by unfold v; omega) hbig)
      exact ⟨t, he.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), tag_map ht⟩)
  have hcap : P.capacity ≤ 2 * (ℓ + 1) * (V + V') := by
    rw [bank_capacity]
    calc
      _ ≤ (k + 1) * (2 * V) + (k' + 1) * (2 * V') := Nat.add_le_add (Fmt.width_payload ..) (Fmt.width_payload ..)
      _ ≤ (ℓ + 1) * (2 * V) + (ℓ + 1) * (2 * V') := by gcongr <;> unfold ℓ <;> omega
      _ = _ := by ring
  intro a b i j
  obtain ⟨s, hs', hnet⟩ := hw a b i j
  refine ⟨s, hs'.trans ?_, hnet⟩
  rw [add_assoc 1, ← bank_capacity]
  exact budget (q := ℓ) (T := T) (v := v) (d := d) hcap hs

end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Contiguous spans in one channel bank

The weighted prefix includes exactly the earlier order indices in the
same contact. Equal order indices are never counted against one
another, so inactive rows can safely duplicate any index.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan
open Coloring Finset

variable {w p n : ℕ}

/-- Fields are contact, length, order and bank start. -/
abbrev Entry (w p n : ℕ) := Format.pair (.addr p) (.pair (.addr w) (.pair (.addr n) (.addr w)))
abbrev Input (w p n : ℕ) := Format.vec n (Entry w p n)

def pack (x : (Input w p n).obj) : (Fragments.Input w p n).obj :=
  (fun c => ∑ j with (x j).1 = c, (x j).2.1,
   fun i => ((x i).1, (∑ j with (x j).1 = (x i).1 ∧ (x j).2.2.1 < (x i).2.2.1, (x j).2.1),
      (x i).2.1, (x i).2.2.2))

def Fits (x : (Input w p n).obj) : Prop :=
  ∀ c, (∑ i with (x i).1 = c, (x i).2.1.val) < 2 ^ w

theorem val_sum {I : Type} (S : Finset I) (y : I → B w)
    (h : (∑ i ∈ S, (y i).val) < 2 ^ w) :
    (∑ i ∈ S, y i).val = ∑ i ∈ S, (y i).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi] at h
    rw [sum_insert hi, sum_insert hi, Fin.val_add, ih (by omega), Nat.mod_eq_of_lt h]

theorem lengths (x : (Input w p n).obj) (h : Fits x) (c : B p) :
    ((pack x).1 c).val = ∑ j with (x j).1 = c, (x j).2.1.val := val_sum _ _ (h c)

theorem starts (x : (Input w p n).obj) (h : Fits x) (i : B n) :
    ((pack x).2 i).2.1.val = ∑ j with (x j).1 = (x i).1 ∧ (x j).2.2.1 < (x i).2.2.1,
      (x j).2.1.val := by
  apply val_sum
  exact (sum_le_sum_of_subset (by intro j hj; simpa using (mem_filter.mp hj).2.1)).trans_lt (h (x i).1)

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-! Compute strict weighted prefixes by looking up the start of the sorted run. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan
open Coloring Finset
variable {w k n : ℕ}

def earlier (f : B n → B k) (x : B n → B w) (i : B n) := ∑ j with f j < f i, x j

private theorem earlier_sorted (f : B n → B k) (x : B n → B w) (i : B n) :
    earlier f x i = ∑ j with j < leader (f ∘ order f) ((order f).symm i), x (order f j) := by
  have hm := order_mono f
  let j := leader (f ∘ order f) ((order f).symm i)
  obtain ⟨he, hl⟩ := leader_spec _ hm ((order f).symm i)
  have hj : f (order f j) = f i := by simpa using he
  have key (t : B n) : f (order f t) < f i ↔ t < j := by
    constructor
    · exact fun h => lt_of_not_ge fun hu => h.not_ge (hj ▸ hm hu)
    · intro h
      refine lt_of_le_of_ne ((hm h.le).trans_eq hj) (fun eq => h.not_ge (hl t ?_))
      simpa using eq
  unfold earlier
  simp only [sum_filter]
  rw [← Equiv.sum_comp (order f) (fun t => if f t < f i then x t else 0)]
  simp only [key, j]

variable (F : Type) [Field F] {t : ℕ}

theorem cheap_prefix (hw : w ≤ t) :
    Cheap F n t (Column n w) (Column n w) (fun x j => ∑ i with i < j, x i) 5 := by
  refine ⟨_, BatchDescent.prefix_sum F n w, ?_⟩
  have he : 2 * w + 100000 * (1 + w) ≤ (100 + t) ^ 5 := by ring_nf; omega
  simp only [Column, Format.width_vec, Format.width_addr]
  linarith only [Nat.mul_le_mul_left (2 ^ n) he]

private abbrev Columns (n k w : ℕ) := Format.pair (Column n k) (Column n w)

theorem cheap_earlier (h : n + k + w ≤ t) :
    Cheap F n t (Columns n k w) (Column n w) (fun z => earlier z.1 z.2) 110 := by
  have hk : n + k ≤ t := by omega
  have hn : n ≤ t := by omega
  have hw : w ≤ t := by omega
  have hi : (Columns n k w).width ≤ 2 ^ n * (100 + t) ^ 1 := by
    simp only [Columns, Column, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have z := Cheap.id F hi
  have σ := z.fst.comp ((cheap_order F n k).widen hk)
  have read := Cheap.lookup F n t (.addr w) hn (by simpa using hw)
  have weights := (z.snd.pair σ).comp read
  have scan := weights.comp (cheap_prefix F hw)
  have l := z.fst.comp ((cheap_sorted_leader F n k).widen hk)
  have inv := z.fst.comp ((cheap_inverse_order F n k).widen hk)
  have key := (l.pair inv).comp (Cheap.lookup F n t (.addr n) hn (by simpa using hn))
  have net := ((scan.pair key).comp read).mono (d := 110) (by decide)
  convert net using 1
  funext z i
  exact earlier_sorted z.1 z.2 i

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-!
# Channel starts

Subtract the prefix in contact order from the prefix in lexicographic
(contact, position) order. Modular arithmetic suffices even if the sum
across different channels overflows.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan

open Coloring Finset
variable {w p n t : ℕ}

private def joint (x : (Entry w p n).obj) : B (p + n) :=
  (Match.rowIndex p n).symm (x.1, x.2.2.1)

private theorem joint_lt (x y : (Entry w p n).obj) :
    joint x < joint y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.2.1 < y.2.2.1) := by
  have h (x y : (Entry w p n).obj) (h : x.1 < y.1) : joint x < joint y := by
    change x.2.2.1.val + 2 ^ n * x.1.val < y.2.2.1.val + 2 ^ n * y.1.val
    have he := Nat.mul_le_mul_left (2 ^ n) (show x.1.val + 1 ≤ y.1.val from h)
    rw [mul_add, mul_one] at he
    have hx := x.2.2.1.isLt
    omega
  rcases lt_trichotomy x.1 y.1 with he | he | he
  · simp [he, h x y he]
  · change (x.2.2.1.val + 2 ^ n * x.1.val < y.2.2.1.val + 2 ^ n * y.1.val) ↔ _
    rw [he]
    simp
  · simp [he.not_gt, he.ne', (h y x he).not_gt]

private theorem start_eq (x : (Input w p n).obj) (i : B n) :
    ((pack x).2 i).2.1 =
      earlier (joint ∘ x) (fun j => (x j).2.1) i -
        earlier (fun j => (x j).1) (fun j => (x j).2.1) i := by
  simp only [pack, earlier, sum_filter, Function.comp_apply, ← sum_sub_distrib, joint_lt]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : (x j).1 < (x i).1
  · simp [h, h.ne]
  · simp [h]

variable (F : Type) [Field F]

theorem entry_width (h : 2 * n + p + w ≤ t) : (Entry w p n).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by
  simp [Entry]; ring_nf; omega

private theorem cheap_joint (h : 2 * n + p + w ≤ t) :
    Cheap F 0 t (Entry w p n) (.addr (p + n)) joint 10 := by
  have x := Cheap.id F (entry_width h)
  have a : Cheap F 0 t (.pair (.addr p) (.addr n)) (.addr (p + n)) (Match.rowIndex p n).symm 2 := by
    refine ⟨_, Match.append_address F p n, ?_⟩
    simp; ring_nf; omega
  exact ((x.fst.pair x.snd.snd.fst).comp a).mono (by decide)

private theorem cheap_sub (h : w ≤ t) :
    Cheap F 0 t (.pair (.addr w) (.addr w)) (.addr w) (fun y => y.1 - y.2) 20 := by
  have x := Cheap.id F (show (Format.pair (.addr w) (.addr w)).width ≤ 2 ^ 0 * (100 + t) ^ 2 by
    simp; ring_nf; omega)
  have neg := x.snd.comp ((Intervals.cheap_neg F w).widen h)
  convert ((x.fst.pair neg).comp (Intervals.cheap_add F h)).mono (d := 20) (by decide) using 1
  funext y
  exact sub_eq_add_neg _ _

theorem cheap_fragments (h : 2 * n + p + w ≤ t) :
    Cheap F n t (Input w p n) (.vec n (Fragments.Entry w p)) (fun x => (pack x).2) 130 := by
  have x := Cheap.id F (entry_width h)
  have keys := Cheap.map _ (fun _ : B n => cheap_joint F h)
  have contacts := Cheap.map _ (fun _ : B n => x.fst)
  have weights := Cheap.map _ (fun _ : B n => x.snd.fst)
  have banks := Cheap.map _ (fun _ : B n => x.snd.snd.snd)
  have before := (keys.pair weights).comp (cheap_earlier F (show n + (p + n) + w ≤ t by omega))
  have base := (contacts.pair weights).comp (cheap_earlier F (show n + p + w ≤ t by omega))
  have sub := Cheap.map _ (fun _ : B n => cheap_sub F (show w ≤ t by omega))
  have start := (before.pair base).zip.comp sub
  have lenPtr := (weights.pair banks).zip
  have record := (contacts.pair (start.pair lenPtr).zip).zip
  convert record.mono (d := 130) (by decide) using 1
  funext x i
  exact Prod.ext rfl (Prod.ext (start_eq x i) rfl)

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-! Generate the channel totals and contiguous fragment runs. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan
open Coloring Finset
variable (F : Type) [Field F] {w p n t : ℕ}

theorem cheap_sum (h : w ≤ t) :
    Cheap F n t (Column n w) (.addr w) (fun y => ∑ i, y i) 10 := by
  have ha : (Format.addr w).width ≤ 2 ^ n * (100 + t) ^ 1 := by
    rw [Format.width_addr, pow_one]
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
  have get := Cheap.project F (A := Column n w) (D := .addr w) (f := fun y => y ⊤)
    (column_width n h) ha (fun j => (⊤, j)) (fun _ _ => rfl)
  have add := Peers.lift F (Intervals.cheap_add F h) (Nat.zero_le n)
  have total := (((cheap_prefix F h).comp get).pair get).comp add
  convert total.mono (d := 10) (by decide) using 1
  funext y
  change (∑ i, y i) = (∑ i with i < ⊤, y i) + y ⊤
  rw [show ({i : B n | i < ⊤} : Finset _) = univ.erase ⊤ by ext; simp [lt_top_iff_ne_top]]
  exact (sum_erase_add _ _ (mem_univ _)).symm

private theorem cheap_amount (h : 2 * n + p + w ≤ t) (a : B p) :
    Cheap F 0 t (Entry w p n) (.addr w) (fun x => if x.1 = a then x.2.1 else 0) 12 := by
  have hi := entry_width h
  have hp : (Format.addr p).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have hw : (Format.addr w).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have x := Cheap.id F hi
  have eq := (x.fst.pair (Cheap.const F hi hp a)).comp (cheap_eq F (show p ≤ t by omega))
  have args := (x.snd.fst.pair (Cheap.const F hi hw 0)).pair eq
  have net := args.comp ((cheap_select F w).widen (show w ≤ t by omega))
  convert net.mono (d := 12) (by decide) using 1
  funext z
  simp

private theorem cheap_lengths (h : 2 * n + p + w ≤ t) :
    Cheap F (n + p) t (Input w p n) (Column p w) (fun x => (pack x).1) 15 := by
  let A := Input w p n
  have one (a : B p) : Cheap F n t A (.addr w) (fun x => (pack x).1 a) 13 := by
    have f := (Cheap.map _ (fun _ : B n => cheap_amount F h a)).comp
      (cheap_sum F (show w ≤ t by omega))
    convert f.mono (d := 13) (by decide) using 1
    funext x
    simp only [pack, Function.comp_apply, sum_filter]
  let C := 2 ^ n * (100 + t) ^ 13
  have each (a : B p) : Circuit F A (.addr w) (fun x => (pack x).1 a) C := by
    obtain ⟨m, hm, hb⟩ := one a
    exact hm.mono (by unfold C; omega)
  let D := Format.vec p A
  have copy : Circuit F A D (fun x _ => x) (A.width + 2 * D.width) :=
    Circuit.project (fun i => i.2) (fun _ _ => rfl)
  have k := copy.comp (Circuit.map _ each)
  refine ⟨_, k, ?_⟩
  obtain ⟨m, _, hb⟩ := one 0
  change A.width + (Format.addr w).width + m ≤ C at hb
  have he := Nat.mul_le_mul_left (2 ^ p) hb
  have hc := Nat.le_mul_of_pos_left C (Nat.two_pow_pos p)
  have hu : 10 * (2 ^ p * C) ≤ 2 ^ (n + p) * (100 + t) ^ 15 := by
    rw [show 2 ^ (n + p) * (100 + t) ^ 15 = (2 ^ p * C) * (100 + t) ^ 2 by
      unfold C; rw [pow_add, show 15 = 13 + 2 from rfl, pow_add]; ac_rfl, mul_comm 10]
    exact Nat.mul_le_mul_left _ (by ring_nf; omega)
  change A.width + (Column p w).width + (A.width + 2 * D.width + 2 ^ p * C) ≤ _
  simp only [Column, D, Format.width_vec]
  linarith only [hu, hb, he, hc, Nat.zero_le (2 ^ p * m), Nat.zero_le (2 ^ p * (Format.addr w).width)]

theorem cheap (w p n : ℕ) :
    Cheap F (n + p) (2 * n + p + w) (Input w p n) (Fragments.Input w p n) pack 131 := by
  have h₁ := cheap_lengths F (le_rfl : 2 * n + p + w ≤ 2 * n + p + w)
  have h₂ := Peers.lift F (cheap_fragments F (le_rfl : 2 * n + p + w ≤ 2 * n + p + w)) (Nat.le_add_right n p)
  exact h₁.pair h₂

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-! # Computing bank offsets and lengths from the ordered spans -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan
open Coloring Finset

abbrev header (w p n : ℕ) := Format.pair (.addr p) (.pair (.addr w) (.addr n))
abbrev entries (w p n : ℕ) := Format.vec n (header w p n)

variable {w p n : ℕ} (x : (entries w p n).obj)

def total := ∑ i, (x i).2.1

def offsets : (Input w p n).obj := fun i =>
  ((x i).1, (x i).2.1, (x i).2.2, ∑ j with j < i, (x j).2.1)

theorem total_val (hx : (∑ i, (x i).2.1.val) < 2 ^ w) :
    (total x).val = ∑ i, (x i).2.1.val := val_sum _ _ hx

theorem offset_val (hx : (∑ i, (x i).2.1.val) < 2 ^ w) (i : B n) :
    ((offsets x i).2.2.2).val = ∑ j with j < i, (x j).2.1.val :=
  val_sum _ _ ((sum_le_sum_of_subset (subset_univ _)).trans_lt hx)

abbrev Row (w p n : ℕ) := Format.pair (.addr w) (Fragments.Input w p n)

def compile : (Row w p n).obj := (total x, pack (offsets x))

variable (F : Type) [Field F]

theorem cheap_entries (w p n : ℕ) :
    Cheap F (n + p) (2 * n + p + w) (entries w p n) (Row w p n) compile 140 := by
  let t := 2 * n + p + w
  have ht : w ≤ t := Nat.le_add_left _ _
  have h₁ : (header w p n).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by
    simp only [header, Format.width_pair, Format.width_addr, pow_zero, one_mul]
    ring_nf
    omega
  have h₂ : (Format.pair (header w p n) (.addr w)).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by
    simp only [header, Format.width_pair, Format.width_addr, pow_zero, one_mul]
    ring_nf
    omega
  have h₃ : (entries w p n).width ≤ 2 ^ n * (100 + t) ^ 2 := by
    rw [entries, Format.width_vec]
    exact Nat.mul_le_mul_left _ (by simpa using h₁)
  have strip := Cheap.map _ (fun _ : B n => (Cheap.id F h₁).snd.fst)
  have size := strip.comp (cheap_sum F ht)
  have offsets' := strip.comp (cheap_prefix F ht)
  have rekey : Cheap F 0 t (.pair (header w p n) (.addr w)) (Entry w p n)
      (fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2)) 3 := by
    let key : (Entry w p n).pins → (Format.pair (header w p n) (.addr w)).pins
      | .inl i => .inl (.inl i)
      | .inr (.inl i) => .inl (.inr (.inl i))
      | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
      | .inr (.inr (.inr i)) => .inr i
    exact Cheap.project F h₂ (entry_width le_rfl) key (by rintro _ (i|i|i|i) <;> rfl)
  have h := (((Cheap.id F h₃).pair offsets').zip.comp (Cheap.map _ (fun _ => rekey)))
  have h' := (Peers.lift F h (Nat.le_add_right n p)).comp (cheap F w p n)
  exact ((Peers.lift F size (Nat.le_add_right n p)).pair h').mono (by decide)

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-! # Recording coincidences among paths from one host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Neighborhood
open Coloring
variable (F : Type) [Field F] {m q t : ℕ}

theorem cheap_equal (hm : m ≤ t) (hq : 2 ^ q ≤ t) :
    Cheap F m t (Rows m q) (.vec m (Format.vec q (.vec q .bit)))
      (fun a x i j => decide (a x i = a x j)) 25 := by
  have cols (i j : B q) := ((column F hm hq i).pair (column F hm hq j)).zip
  have test (i j : B q) := (cols i j).comp (Cheap.map _ (fun _ => cheap_eq F hm))
  have all := Cheap.share _ (fun i => Cheap.share _ (test i) hq) hq
  let X := Format.vec q (.vec q (.vec m .bit))
  let Y := Format.vec m (Format.vec q (.vec q .bit))
  have hb : Y.width ≤ 2 ^ m * (100 + t) ^ 2 := by
    simp only [Y, Format.width_vec]
    rw [Format.width_bit, mul_one]
    apply Nat.mul_le_mul_left
    nlinarith only [Nat.mul_le_mul hq hq]
  have hc : X.width = Y.width := by simp only [X, Y, Format.width_vec]; ring
  have copy : Cheap F m t X Y (fun a x i j => a i j x) 3 :=
    Cheap.project F (hc.le.trans hb) hb (fun z => (z.2.1, z.2.2.1, z.1, z.2.2.2)) fun _ _ => rfl
  exact (all.comp copy).mono (by decide)

end Unification.OmegaNetworks.Compression.Assembly.Neighborhood
end
