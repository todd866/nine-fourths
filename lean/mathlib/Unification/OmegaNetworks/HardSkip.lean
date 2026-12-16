-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardDispatch

/-! # Numbering a pair's virtual bits by whole channels -/

noncomputable section
namespace Unification.OmegaNetworks.Processor

open Diagonal
variable {R : ℕ} {E J : Type} {src dst : E → Fin R}

/-- The bits with any one key have identical endpoints. -/
structure Channels (src dst : E → Fin R) (J : Type) where
  width : J → ℕ
  left : J → Fin R
  right : J → Fin R
  label : E ≃ (Σ j, Fin (width j))
  src_eq : ∀ e, src e = left (label e).1
  dst_eq : ∀ e, dst e = right (label e).1

namespace Channels

variable [Fintype E] [Fintype J] [LinearOrder J] (c : Channels src dst J)

def widthAt (u v : Fin R) (j : J) : ℕ :=
  if c.left j = u ∧ c.right j = v ∨ c.left j = v ∧ c.right j = u then c.width j else 0

abbrev Block (u v : Fin R) := Lex (Σ j, Fin (c.widthAt u v j))

private def send {u v : Fin R} (i : Links.Between src dst u v) : c.Block u v :=
  ⟨(c.label i).1, ⟨(c.label i).2.val, by
    have h := i.property
    rw [c.src_eq, c.dst_eq] at h
    rw [widthAt, ite_eq_left h]
    exact (c.label i).2.isLt⟩⟩

omit [Fintype J] [LinearOrder J] in
private theorem sigma_eq {w : J → ℕ} {x y : (Σ j, Fin (w j))}
    (hf : x.1 = y.1) (hs : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨i, v⟩
  rcases y with ⟨j, u⟩
  change i = j at hf
  subst j
  rw [show v = u from Fin.ext hs]

private def blockEquiv (u v : Fin R) : Links.Between src dst u v ≃ c.Block u v :=
  Equiv.ofBijective (c.send (u := u) (v := v)) ⟨by
    intro x y h
    apply Subtype.ext
    apply c.label.injective
    have ha := congrArg Sigma.fst h
    have hb := congrArg (fun z => z.2.val) h
    exact sigma_eq ha hb, by
    intro t
    let j := t.1
    have hl : t.2.val < c.widthAt u v j := t.2.isLt
    unfold widthAt at hl
    split at hl
    · rename_i h
      let e := c.label.symm ⟨j, ⟨t.2.val, hl⟩⟩
      have he : c.label e = ⟨j, ⟨t.2.val, hl⟩⟩ := c.label.apply_symm_apply _
      have hp : src e = u ∧ dst e = v ∨ src e = v ∧ dst e = u := by
        rw [c.src_eq, c.dst_eq, he]
        exact h
      have ha := congrArg Sigma.fst he
      have hb := congrArg (fun z => z.2.val) he
      exact ⟨⟨e, hp⟩, sigma_eq ha hb⟩
    · omega⟩

theorem count (u v : Fin R) : Links.count src dst u v = ∑ j, c.widthAt u v j := by
  rw [Links.count, Fintype.card_congr (c.blockEquiv u v)]
  simp [Block]

def serial : Links.Numbering src dst :=
  fun u v => (Fintype.orderIsoFinOfCardEq (c.Block u v)
    (Fintype.card_congr (c.blockEquiv u v).symm)).toEquiv.trans (c.blockEquiv u v).symm

theorem serial_value {u v : Fin R} (x : Links.Between src dst u v) :
    ((c.serial u v).symm x).val =
      start (c.widthAt u v) (c.label x).1 + (c.label x).2.val :=
  serial_rank _ _ (c.blockEquiv u v x)

end Channels
end Unification.OmegaNetworks.Processor
end

section
/-! # Arithmetic form of the physical address at either end of a link -/

namespace Unification.OmegaNetworks.Diagonal.Links

variable {R N : ℕ}

def skip (q : Fin R → Fin R → ℕ) (u v : Fin R) := ∑ j ∈ Finset.Iio v, (q u j / R + 1)

/-- The parity bit identifies the endpoint and the position modulo
the processor count identifies the relay. -/
def wireAddress (R N u k base : ℕ) :=
  2 * base + 2 * (k / R) + (if u < k % R then 0 else 1) + (N / (4 * R)) * ((u + k % R) % R)

variable {q : Fin R → Fin R → ℕ} (hs : ∀ u v, q u v = q v u)
  (hq : ∀ u, ∑ v, q u v ≤ N / 64) (hn : 64 * R ^ 2 ≤ N)

theorem address_leg (l : Leg q) :
    (address (slot hs hq hn l)).val =
      wireAddress R N l.2.val.val l.1.2.val (skip q l.2.val (other l)) := by
  have he : (link l).val.1 + (link l).val.2 = l.2.val + via l.1 := by
    unfold link
    split
    · rfl
    · exact add_comm _ _
  change position l + N / (4 * R) * ((link l).val.1 + (link l).val.2).val = _
  rw [he]
  unfold position wireAddress
  rw [Nat.mul_add]
  rfl

end Unification.OmegaNetworks.Diagonal.Links

namespace Unification.OmegaNetworks.Processor.Vector.packed
open Coloring Diagonal.Links

variable {F S : Type} [Field F] {w : ℕ} {U : Coloring.Format}
  {inp : S → U.obj} {u k b : Array S w} {R N c : ℕ}

theorem wire_address (hR : 0 < R) (hR' : 2 * R ≤ 2 ^ w)
    (hu : packed F inp u c) (hk : packed F inp k c) (hb : packed F inp b c)
    (hu' : ∀ s i, u s i < R) (hk' : fits k) (hb' : fits b) :
    packed F inp (fun s i => wireAddress R N (u s i) (k s i) (b s i)) (c + 64) := by
  let via (s : S) (i : B w) := k s i % R
  have hv' : fits via := by intro s i; have := Nat.mod_lt (k s i) hR; unfold via; omega
  have hu'' : fits u := by intro s i; have := hu' s i; omega
  have hplus : fits (fun s i => u s i + via s i) := by
    intro s i
    have := hu' s i
    have := Nat.mod_lt (k s i) hR
    change u s i + k s i % R < _
    omega
  have hv := hk.unary hk' (fun t => t % R)
  have hh := ((hu.add hv).unary hplus (fun x => (N / (4 * R)) * (x % R)))
  have ix := (hb.unary hb' (2*·)).add (hk.unary hk' (fun x => 2 * (x / R)))
  have bit := hu.select hv (const F inp (fun _ => 0) hu.width) (const F inp (fun _ => 1) hu.width)
    hu'' hv'
  exact ((ix.add bit).add hh).mono (by omega)

end Unification.OmegaNetworks.Processor.Vector.packed
end

section
/-!
# Inverting the physical link schedule

Parity recovers the sending endpoint. Prefix intervals identify its
partner. The quotient inside the interval and the relay identify the
virtual bit. Unused positions, including holes at interval boundaries,
are rejected by the final index check.
-/

namespace Unification.OmegaNetworks.Diagonal.Links

open Finset
variable {R N : ℕ} (q : Fin R → Fin R → ℕ)

theorem skip_step (u : Fin R) {a b : Fin R} (hab : a < b) :
    skip q u a + (q u a / R + 1) ≤ skip q u b := by
  have h : insert a (Iio a) ⊆ Iio b := by
    intro c hc
    simp only [mem_insert, mem_Iio] at hc ⊢
    omega
  have hh := sum_le_sum_of_subset (f := fun c => q u c / R + 1) h
  rw [sum_insert (by simp)] at hh
  exact (Nat.add_comm ..).le.trans hh

private theorem candidates (a : Fin R) (i : ℕ) :
    (univ.filter (fun b => skip q a b ≤ i)).Nonempty := by
  let b : Fin R := ⟨0, a.pos⟩
  have hb : Iio b = ∅ := by ext t; simp [b, Fin.lt_def]
  exact ⟨b, mem_filter.mpr ⟨mem_univ _, by simp [skip, hb]⟩⟩

def partner (a : Fin R) (i : ℕ) : Fin R :=
  (univ.filter (fun b => skip q a b ≤ i)).max' (candidates q a i)

theorem partner_spec (a : Fin R) (i : ℕ) :
    skip q a (partner q a i) ≤ i ∧ ∀ b, skip q a b ≤ i → b ≤ partner q a i :=
  ⟨(mem_filter.mp (max'_mem _ (candidates q a i))).2,
    fun b h => le_max' _ b (mem_filter.mpr ⟨mem_univ _, h⟩)⟩

theorem le_partner (a b : Fin R) (i : ℕ) : b ≤ partner q a i ↔ skip q a b ≤ i := by
  obtain ⟨hi, h⟩ := partner_spec q a i
  refine ⟨fun hb => ?_, h b⟩
  rcases hb.eq_or_lt with rfl | hb
  · exact hi
  · exact (Nat.le_add_right ..).trans ((skip_step q a hb).trans hi)

private theorem partner_at (a b : Fin R) (k : ℕ) (hk : k < q a b) :
    partner q a (skip q a b + k / R) = b := by
  obtain ⟨hi, h⟩ := partner_spec q a (skip q a b + k / R)
  apply le_antisymm _ (h b (Nat.le_add_right ..))
  by_contra! h'
  have := skip_step q a h'
  have := Nat.div_le_div_right (c := R) hk.le
  omega

def sender (p : Slot R N) : Fin R :=
  if p.2.val % 2 = 0 then p.1.val.1 else p.1.val.2

def relay (p : Slot R N) : Fin R :=
  if p.2.val % 2 = 0 then p.1.val.2 else p.1.val.1

def mate (p : Slot R N) : Fin R := partner q (sender p) (p.2.val / 2)

def index (p : Slot R N) : ℕ :=
  R * (p.2.val / 2 - skip q (sender p) (mate q p)) + (relay p).val

def active (p : Slot R N) : Prop :=
  sender p ≠ mate q p ∧ index q p < q (sender p) (mate q p)

variable {q} (hs : ∀ u v, q u v = q v u) (hq : ∀ u, ∑ v, q u v ≤ N / 64)
  (hn : 64 * R ^ 2 ≤ N)

include hs in
private theorem key (l : Leg q) : l.2.val ≠ other l ∧ l.1.2.val < q l.2.val (other l) := by
  have hp := l.1.1.property
  unfold other
  split
  · rename_i he
    rw [he]
    exact ⟨hp.ne, l.1.2.isLt⟩
  · rename_i he
    rw [l.2.property.1.resolve_left he]
    exact ⟨hp.ne', l.1.2.isLt.trans_eq (hs _ _)⟩

theorem read_slot (l : Leg q) :
    let p := slot hs hq hn l
    sender p = l.2.val ∧ relay p = via l.1 ∧ mate q p = other l ∧ index q p = l.1.2.val := by
  intro p
  have hpair : sender p = l.2.val ∧ relay p = via l.1 := by
    unfold sender relay p slot link position
    split <;> simp_all
  have hp : p.2.val / 2 = skip q l.2.val (other l) + l.1.2.val / R := by
    change (2 * (skip q l.2.val (other l) + l.1.2.val / R) + _) / 2 = _
    split <;> omega
  have hm : mate q p = other l := by
    rw [mate, hpair.1, hp, partner_at q _ _ _ (key hs l).2]
  refine ⟨hpair.1, hpair.2, hm, ?_⟩
  rw [index, hpair.1, hpair.2, hm, hp, Nat.add_sub_cancel_left]
  exact (Nat.add_comm ..).trans (Nat.mod_add_div ..)

private theorem sender_ne (p : Slot R N) : sender p ≠ relay p := by
  unfold sender relay
  split <;> have := p.1.property <;> omega

theorem mod_index (p : Slot R N) : index q p % R = (relay p).val := by
  simp [index, Nat.add_mod, Nat.mod_eq_of_lt (relay p).isLt]

private theorem slot_ext {p t : Slot R N} (ha : sender p = sender t) (hb : relay p = relay t)
    (hm : mate q p = mate q t) (hi : index q p = index q t) : p = t := by
  have hv (z : Slot R N) : skip q (sender z) (mate q z) ≤ z.2.val / 2 :=
    (partner_spec q _ _).1
  have hd := hv p
  have he := hv t
  rw [index, index, ha, hb, hm] at hi
  rw [ha, hm] at hd
  have hhalf := Nat.eq_of_mul_eq_mul_left (sender p).pos (Nat.add_right_cancel hi)
  have hp := p.1.property
  have ht := t.1.property
  unfold sender at ha
  unfold relay at hb
  split_ifs at ha hb <;> exact Prod.ext (Subtype.ext (Prod.ext (by omega) (by omega))) (by omega)

include hs in
private theorem make_leg (a b : Fin R) (k : ℕ)
    (hne : a ≠ b) (hk : k < q a b) (hv : a.val ≠ k % R) :
    ∃ l : Leg q, l.2.val = a ∧ other l = b ∧ l.1.2.val = k := by
  have hh (v : Virtual q) (he : v.2.val = k) : a ≠ via v := by
    intro h
    apply hv
    exact (congrArg Fin.val h).trans (congrArg (· % R) he)
  rcases lt_or_gt_of_ne hne with h | h
  · let v : Virtual q := ⟨⟨(a, b), h⟩, ⟨k, hk⟩⟩
    let l : Leg q := ⟨v, a, .inl rfl, hh v rfl⟩
    exact ⟨l, rfl, by simp [l, v, other], rfl⟩
  · let v : Virtual q := ⟨⟨(b, a), h⟩, ⟨k, hk.trans_eq (hs a b)⟩⟩
    let l : Leg q := ⟨v, a, .inr rfl, hh v rfl⟩
    exact ⟨l, rfl, by simp [l, v, other, hne], rfl⟩

/-- An arithmetic decoder recognizes exactly the occupied slots. -/
theorem active_iff (p : Slot R N) : active q p ↔ p ∈ Set.range (slot hs hq hn) := by
  constructor
  · intro h
    have hv : (sender p).val ≠ index q p % R := by
      rw [mod_index]
      exact fun h => sender_ne p (Fin.ext h)
    obtain ⟨l, ha, hb, hk⟩ := make_leg hs _ _ _ h.1 h.2 hv
    obtain ⟨h₁, h₂, h₃, h₄⟩ := read_slot hs hq hn l
    refine ⟨l, slot_ext (h₁.trans ha) ?_ (h₃.trans hb) (h₄.trans hk)⟩
    rw [h₂]
    exact Fin.ext ((congrArg (· % R) hk).trans (mod_index p))
  · rintro ⟨l, rfl⟩
    obtain ⟨h₁, _, h₃, h₄⟩ := read_slot hs hq hn l
    rw [active, h₁, h₃, h₄]
    exact key hs l

private theorem legs {l k : Leg q} (hl : l.1 = k.1) :
    l = k ∨ other l = k.2.val ∧ other k = l.2.val := by
  rcases l with ⟨v, a, ha, ha'⟩
  rcases k with ⟨w, b, hb, hb'⟩
  change v = w at hl
  subst w
  by_cases he : a = b
  · left; subst b; rfl
  · right
    unfold other
    dsimp only
    grind

private theorem opposite_leg (l : Leg q) (h : other l ≠ via l.1) :
    ∃ k : Leg q, k.1 = l.1 ∧ k.2.val = other l ∧ other k = l.2.val := by
  have he : other l = l.1.1.val.1 ∨ other l = l.1.1.val.2 := by
    unfold other
    split <;> simp
  let k : Leg q := ⟨l.1, other l, he, h⟩
  rcases legs (l := l) (k := k) rfl with hh | hh
  · have hh' : l.2.val = other l := congrArg (fun z : Leg q => z.2.val) hh
    have := l.2.property.1
    have := l.1.1.property
    unfold other at hh'
    grind
  · exact ⟨k, rfl, rfl, hh.2⟩

/-- At a relay the peer leg has the same bit index and reversed endpoints. -/
def peer (q : Fin R → Fin R → ℕ) (p : Slot R N) :=
  wireAddress R N (mate q p).val (index q p) (skip q (mate q p) (sender p))

private theorem peer_leg {l k : Leg q} (hv : l.1 = k.1)
    (ha : other l = k.2.val) (hb : other k = l.2.val) :
    peer q (slot hs hq hn l) = (address (slot hs hq hn k)).val := by
  obtain ⟨h₁, _, h₃, h₄⟩ := read_slot hs hq hn l
  have hi := congrArg (fun b : Virtual q => b.2.val) hv
  rw [peer, h₁, h₃, h₄, ha, ← hb, hi, address_leg]

/-- The tape may be extended arbitrarily outside its valid addresses.
Only an active relay with a second leg reads the peer address. -/
def relayCheck (q : Fin R → Fin R → ℕ) (u : Fin R) (t : ℕ → Bool) (p : Slot R N) : Prop :=
  (¬active q p → u = p.1.val.1 → t (address p).val = false) ∧
  (active q p → relay p = u → mate q p ≠ u → t (address p).val = t (peer q p))

theorem valid_iff_check (u : Fin R) (t : ℕ → Bool) :
    valid hs hq hn u (fun i => t i.val) ↔ ∀ p : Slot R N, sees u p.1 → relayCheck q u t p := by
  constructor
  · intro h p _
    constructor
    · intro he hu
      exact h.2 p (fun hp => he ((active_iff hs hq hn p).mpr hp)) hu
    · intro ha hr hm
      obtain ⟨l, rfl⟩ := (active_iff hs hq hn p).mp ha
      obtain ⟨_, hv, he, _⟩ := read_slot hs hq hn l
      rw [hv] at hr
      rw [he, ← hr] at hm
      obtain ⟨k, hk, h₁, h₂⟩ := opposite_leg l hm
      rw [peer_leg hs hq hn hk.symm h₁.symm h₂]
      exact h.1 l k hk.symm hr
  · intro h
    constructor
    · intro l k hv hu
      rcases legs hv with rfl | ⟨ha, hb⟩
      · rfl
      · let p := slot hs hq hn l
        have hh := (h p ((incident l u).mpr (.inr hu.symm))).2
        have he := read_slot hs hq hn l
        have hm : mate q p ≠ u := by rw [he.2.2.1, ha, ← hu, hv]; exact k.2.property.2
        have ht := hh ((active_iff hs hq hn p).mpr ⟨l, rfl⟩) (he.2.1.trans hu) hm
        rwa [peer_leg hs hq hn hv ha hb] at ht
    · intro p hp hu
      exact (h p (.inl hu)).1 (fun h => hp ((active_iff hs hq hn p).mp h)) hu

end Unification.OmegaNetworks.Diagonal.Links
end

section
/-! # Batched binary search on prefix intervals -/

namespace Unification.OmegaNetworks.Processor.Vector.packed

open Coloring Diagonal.Links
variable {F S : Type} [Field F] {w R : ℕ} {U : Coloring.Format} {inp : S → U.obj}

private def state (inp : S → U.obj) (x : Array S w) (s : S) : (U.pair (Perm w)).obj :=
  (inp s, fun i => Fin.ofNat (2 ^ w) (x s i))

/-- Each step gets the unchanged input and the current vector. Track
actual gate counts to avoid raising the cost exponent at every step. -/
private theorem evolve (z : ℕ → Array S w) {c : ℕ} (init : packed F inp (z 0) c)
    (next : ∀ k < w, packed F (state inp (z k)) (z (k + 1)) c) :
    packed F inp (z w) (c + 2) := by
  let T := 2 ^ w * (100 + w) ^ c
  have hi := init.width
  have run (k : ℕ) (hk : k ≤ w) : ∃ g m, Circuit F U (Perm w) g m ∧
      U.width + (Perm w).width + m ≤ (1 + 7 * k) * T ∧
      ∀ s i, g (inp s) i = Fin.ofNat (2 ^ w) (z k s i) := by
    induction k with
    | zero =>
      obtain ⟨g, ⟨m, hg, hm⟩, he⟩ := init
      exact ⟨g, m, hg, by simpa [T] using hm, he⟩
    | succ k ih =>
      obtain ⟨g, m, hg, hm, he⟩ := ih (by omega)
      obtain ⟨f, ⟨n, hf, hn⟩, he'⟩ := next k (by omega)
      refine ⟨_, _, ((Circuit.id F U).pair hg).comp hf, ?_, ?_⟩
      · rw [show (1 + 7 * (k + 1)) * T = (1 + 7 * k) * T + 7 * T by ring]
        omega
      · intro s i
        change f (inp s, g (inp s)) i = _
        rw [funext (he s)]
        exact he' s i
  obtain ⟨g, m, hg, hm, he⟩ := run w le_rfl
  refine ⟨g, ⟨m, hg, hm.trans ?_⟩, he⟩
  rw [mul_comm (1 + 7 * w), pow_add, ← mul_assoc (2 ^ w)]
  apply Nat.mul_le_mul_left
  nlinarith

private theorem state_width {c : ℕ} (hi : U.width ≤ 2 ^ w * (100 + w) ^ c) :
    (U.pair (Perm w)).width ≤ 2 ^ w * (100 + w) ^ (c + 2) := by
  rw [Coloring.Format.width_pair, Coloring.Format.width_vec, Coloring.Format.width_addr]
  have hp : 1 ≤ (100 + w) ^ c := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 2 ^ w * ((100 + w) ^ c + w) := by rw [mul_add]; omega
    _ ≤ _ := by
      rw [pow_add]
      apply Nat.mul_le_mul_left
      have he := Nat.mul_le_mul_right w hp
      have hh := Nat.mul_le_mul_left ((100 + w) ^ c) (show 1 + w ≤ (100 + w) ^ 2 by nlinarith)
      rw [mul_add] at hh
      omega

private theorem old {x y : Array S w} {c : ℕ} (hf : packed F inp x c) :
    packed F (state inp y) x (c + 5) := by
  have hp := (Cheap.id F (state_width hf.width)).fst
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, (hp.comp hg).mono (by omega), he⟩

private theorem current (x : Array S w) {c : ℕ} (hi : U.width ≤ 2 ^ w * (100 + w) ^ c) :
    packed F (state inp x) x (c + 5) :=
  ⟨_, (Cheap.id F (state_width hi)).snd.mono (by omega), fun _ _ => rfl⟩

variable [NeZero R] {a b : S → B w → Fin R} {q : S → Fin R → Fin R → ℕ} {c : ℕ}

theorem entry (hw : R ^ 2 ≤ 2 ^ w) (hq : packed F inp (matrix w q) c)
    (ha : packed F inp (fun s i => (a s i).val) c)
    (hb : packed F inp (fun s i => (b s i).val) c) :
    packed F inp (fun s i => q s (a s i) (b s i)) (c + 30) := by
  have hf : fits (fun s i => (a s i).val) :=
    fun s i => (a s i).isLt.trans_le ((Nat.le_pow (by decide : 0 < 2)).trans hw)
  have h := (hq.lookup ((ha.unary hf (· * R)).add hb)).mono (n := c + 30) (by omega)
  simpa only [matrix_index hw] using h

private def approx (w p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let y := approx w p k + 2 ^ (w - (k + 1))
    if y ≤ p then y else approx w p k

private theorem approx_le (w p k : ℕ) : approx w p k ≤ p := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => simp only [approx]; split <;> assumption

private theorem approx_eq {w p : ℕ} (hp : p < 2 ^ w) : approx w p w = p := by
  have up (k : ℕ) (hk : k ≤ w) : p < approx w p k + 2 ^ (w - k) := by
    induction k with
    | zero => simpa [approx] using hp
    | succ k ih =>
      have h := ih (by omega)
      rw [show w - k = (w - (k + 1)) + 1 by omega, pow_succ] at h
      simp only [approx]
      split <;> omega
  have := up w le_rfl
  have := approx_le w p w
  simp only [Nat.sub_self, pow_zero] at *
  omega

/-- Find the last prefix offset not exceeding each query. The circuit
tests one candidate per lane per bit of the partner index. -/
theorem search {j : Array S w} (hw : R ^ 2 ≤ 2 ^ w)
    (hskip : packed F inp (matrix w (fun s => skip (q s))) c)
    (ha : packed F inp (fun s i => (a s i).val) c) (hj : packed F inp j c)
    (hb : ∀ s u v, skip (q s) u v < 2 ^ w) (hfit : fits j) :
    packed F inp (fun s i => (partner (q s) (a s i) (j s i)).val) (c + 64) := by
  let p s i := partner (q s) (a s i) (j s i)
  have hR : R ≤ 2 ^ w := (Nat.le_pow (by decide : 0 < 2)).trans hw
  let z (k : ℕ) (s : S) (i : B w) := approx w (p s i).val k
  have hz k s i : z k s i < R := (approx_le ..).trans_lt (p s i).isLt
  have init : packed F inp (z 0) (c + 62) :=
    (const F inp (fun _ => 0) ha.width).mono (by omega)
  have next (k : ℕ) (_ : k < w) : packed F (state inp (z k)) (z (k + 1)) (c + 62) := by
    let f x := if x + 2 ^ (w - (k + 1)) < R then x + 2 ^ (w - (k + 1)) else x
    let b (s : S) (i : B w) : Fin R := ⟨f (z k s i), by
      unfold f
      split
      · assumption
      · exact hz k _ _⟩
    have hcur := current (inp := inp) (F := F) (z k) ha.width
    have hc : packed F (state inp (z k)) (fun s i => (b s i).val) (c + 17) :=
      hcur.unary (fun s i => (hz k s i).trans_le hR) f
    have hcost := entry hw ((old hskip).mono (by omega)) ((old ha).mono (by omega)) hc
    have hnew := (old hj).select hcost hcur hc hfit (fun s i => hb s _ _)
    convert hnew.mono (n := c + 62) (by omega) using 1
    funext s i
    have hi := le_partner (q s) (a s i) (b s i) (j s i)
    change (b s i).val ≤ (p s i).val ↔ _ at hi
    have hp := (p s i).isLt
    change (if z k s i + 2 ^ (w - (k + 1)) ≤ (p s i).val then z k s i + 2 ^ (w - (k + 1))
      else z k s i) = _
    have he : (b s i).val = f (z k s i) := rfl
    unfold f at he
    split_ifs at he ⊢ <;> omega
  have he : z w = (fun s i => (p s i).val) :=
    funext fun s => funext fun i => approx_eq ((p s i).isLt.trans_le hR)
  have h := evolve z init next
  rwa [he] at h

end Unification.OmegaNetworks.Processor.Vector.packed
end

section
/-! # Reading a link when a worker is itself the intermediate processor -/

namespace Unification.OmegaNetworks.Diagonal.Links
variable {R N : ℕ} {q : Fin R → Fin R → ℕ}

def endAddress (R N u a b k x y : ℕ) :=
  let left := wireAddress R N a k x
  let right := wireAddress R N b k y
  if u = k % R then (if u = a then right else left) else (if u = a then left else right)

theorem endpoint_address (hs : ∀ u v, q u v = q v u)
    (hq : ∀ u, ∑ v, q u v ≤ N / 64) (hn : 64 * R ^ 2 ≤ N)
    (z : Virtual q) (u : Fin R) (hu : sees u z.1) :
    let a := z.1.val.1
    let b := z.1.val.2
    (address (slot hs hq hn (endpointLeg z u hu))).val =
      endAddress R N u.val a.val b.val z.2.val (skip q a b) (skip q b a) := by
  intro a b
  rw [address_leg]
  have hv (u : Fin R) : u.val = z.2.val % R ↔ u = via z := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  unfold endAddress
  simp only [hv, ← Fin.ext_iff]
  have hne : z.1.val.2 ≠ z.1.val.1 := z.1.property.ne'
  unfold endpointLeg
  by_cases h : u = via z
  · rw [dite_eq_right (not_ne_iff.mpr h), ite_eq_left h]
    rcases hu with rfl | rfl
    · rw [dite_eq_left rfl]; simp [other, a, b, hne]
    · rw [dite_eq_right hne]; simp [other, a, b, hne]
  · rw [dite_eq_left h, ite_eq_right h]
    rcases hu with rfl | rfl
    · simp [other, a, b]
    · simp [other, a, b, hne]

end Unification.OmegaNetworks.Diagonal.Links

namespace Unification.OmegaNetworks.Processor.Vector.packed
open Coloring Diagonal.Links
variable {F S : Type} [Field F] {w : ℕ} {U : Coloring.Format}
  {inp : S → U.obj} {f g u a b k x y : Array S w} {R N c d e t : ℕ}

theorem choose_eq (hf : packed F inp f c) (hg : packed F inp g d)
    (hx : packed F inp x e) (hy : packed F inp y t) (hf' : fits f) (hg' : fits g) :
    packed F inp (fun s i => if f s i = g s i then x s i else y s i)
      (max (max c d) (max e t) + 24) := by
  have h := hf.select hg hy (hg.select hf hy hx hg' hf') hf' hg'
  convert h.mono (n := max (max c d) (max e t) + 24) (by omega) using 1
  funext s i
  split_ifs <;> omega

theorem end_address (hR : 0 < R) (hR' : 2 * R ≤ 2 ^ w)
    (hu : packed F inp u c) (ha : packed F inp a c) (hb : packed F inp b c)
    (hk : packed F inp k c) (hx : packed F inp x c) (hy : packed F inp y c)
    (hu' : fits u) (ha' : ∀ s i, a s i < R) (hb' : ∀ s i, b s i < R)
    (hk' : fits k) (hx' : fits x) (hy' : fits y) :
    packed F inp (fun s i => endAddress R N (u s i) (a s i) (b s i) (k s i) (x s i) (y s i))
      (c + 128) := by
  have ha'' : fits a := by intro s i; have := ha' s i; omega
  have hm := hk.unary hk' (· % R)
  have hm' : fits (fun s i => k s i % R) := by
    intro s i
    exact (Nat.mod_lt _ hR).trans_le (by omega)
  have hl := wire_address (N := N) hR hR' ha hk hx ha' hk' hx'
  have hr := wire_address (N := N) hR hR' hb hk hy hb' hk' hy'
  exact (hu.choose_eq hm (hu.choose_eq ha hr hl hu' ha'') (hu.choose_eq ha hl hr hu' ha'')
    hu' hm').mono (by omega)

end Unification.OmegaNetworks.Processor.Vector.packed
end

section
/-! # Simultaneous decoding of occupied positions on physical links -/

namespace Unification.OmegaNetworks.Diagonal.Links

variable {R N : ℕ} {q : Fin R → Fin R → ℕ}

theorem skip_lt_of_load (hq : ∀ u, ∑ v, q u v ≤ N / 64) (hn : 64 * R ^ 2 ≤ N) (u v : Fin R) :
    skip q u v < N := by
  calc
    _ ≤ ∑ z, (q u z / R + 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ z, (q u z + 1) := Finset.sum_le_sum (fun z _ => Nat.add_le_add_right (Nat.div_le_self ..) 1)
    _ ≤ N / 64 + R := by simp [Finset.sum_add_distrib, hq]
    _ < N := by have := u.pos; have := Nat.le_pow (a := R) (by decide : 0 < 2); omega

theorem index_lt_of_size (p : Slot R N) : index q p < N := by
  have h := (Nat.mul_le_mul_left R p.2.isLt).trans (show R * (N / (4 * R)) ≤ N / 4 by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _)
  have h' := Nat.mul_le_mul_left R
    (show p.2.val / 2 - skip q (sender p) (mate q p) ≤ p.2.val by omega)
  rw [Nat.mul_succ] at h
  unfold index
  omega

end Unification.OmegaNetworks.Diagonal.Links

namespace Unification.OmegaNetworks.Processor.Vector.packed

open Coloring Diagonal.Links
variable {F S : Type} [Field F] {w R N c : ℕ} {U : Coloring.Format} {inp : S → U.obj}

/-- Subtract ordered operands by modular addition. -/
theorem sub {f g : Array S w} {m n : ℕ}
    (hf : packed F inp f m) (hg : packed F inp g n) (hfit : fits g)
    (hle : ∀ s i, g s i ≤ f s i) :
    packed F inp (fun s i => f s i - g s i) (max m n + 20) := by
  obtain ⟨a, ha, he⟩ := hf.add (hg.unary hfit (fun k => 2 ^ w - k))
  refine ⟨a, ha.mono (by omega), fun s i => ?_⟩
  rw [he]
  apply Fin.ext
  change (f s i + (2 ^ w - g s i)) % 2 ^ w = (f s i - g s i) % 2 ^ w
  have := hle s i
  have := hfit s i
  rw [show f s i + (2 ^ w - g s i) = f s i - g s i + 2 ^ w by omega, Nat.add_mod_right]

variable [NeZero R] {q : S → Fin R → Fin R → ℕ} {p : S → B w → Slot R N}

/-- Compute the partner, index, length and peer address for each lane.
A peer address is used only when the partner leg exists. -/
theorem decode_slot (hn : 64 * R ^ 2 ≤ N) (hw : N ≤ 2 ^ w)
    (hq : ∀ s u, ∑ v, q s u v ≤ N / 64)
    (hcount : packed F inp (matrix w q) c)
    (hskip : packed F inp (matrix w (fun s => skip (q s))) c)
    (ha : packed F inp (fun s i => (sender (p s i)).val) c)
    (hb : packed F inp (fun s i => (relay (p s i)).val) c)
    (hj : packed F inp (fun s i => (p s i).2.val / 2) c) :
    packed F inp (fun s i => (mate (q s) (p s i)).val) (c + 200) ∧
    packed F inp (fun s i => Diagonal.Links.index (q s) (p s i)) (c + 200) ∧
    packed F inp (fun s i => q s (sender (p s i)) (mate (q s) (p s i))) (c + 200) ∧
    packed F inp (fun s i => peer (q s) (p s i)) (c + 200) := by
  have hr : R ^ 2 ≤ 2 ^ w := by omega
  have hr' : 2 * R ≤ 2 ^ w := by have he : R ≤ R ^ 2 := Nat.le_pow (by decide); omega
  have hfit (s) (u v : Fin R) : skip (q s) u v < 2 ^ w := (skip_lt_of_load (hq s) hn u v).trans_le hw
  have hj' : fits (fun s i => (p s i).2.val / 2) := by
    intro s i
    have := (p s i).2.isLt
    have := Nat.div_le_self N (4 * R)
    dsimp
    omega
  let b s i := mate (q s) (p s i)
  let a s i := sender (p s i)
  have hm : packed F inp (fun s i => (b s i).val) (c + 64) := search hr hskip ha hj hfit hj'
  have askip := hskip.mono (n := c + 64) (by omega)
  have asrc := ha.mono (n := c + 64) (by omega)
  have hl := entry hr askip asrc hm
  have hrgt := entry hr askip hm asrc
  have hc := entry hr (hcount.mono (by omega)) asrc hm
  have hk := hj.sub hl (fun s i => hfit s _ _) (fun s i => (partner_spec _ _ _).1)
  have hk' : fits (fun s i => (p s i).2.val / 2 - skip (q s) (a s i) (b s i)) :=
    fun s i => (Nat.sub_le ..).trans_lt (hj' s i)
  have hidx : packed F inp (fun s i => Diagonal.Links.index (q s) (p s i)) (c + 136) :=
    ((hk.unary hk' (R * ·)).add hb).mono (by omega)
  exact ⟨hm.mono (by omega), hidx.mono (by omega), hc.mono (by omega),
    wire_address (NeZero.pos R) hr' (hm.mono (by omega)) hidx (hrgt.mono (by omega))
      (fun s i => (b s i).isLt) (fun s i => (index_lt_of_size _).trans_le hw) (fun s i => hfit s _ _)⟩

end Unification.OmegaNetworks.Processor.Vector.packed
end

/-! # Enumerating the incident links of one processor in parallel -/

noncomputable section
namespace Unification.OmegaNetworks.Processor.Vector.packed

open Coloring Diagonal.Links

variable {F S : Type} [Field F] {w R N c : ℕ} {U : Coloring.Format} {inp : S → U.obj}

/-- Repeated lanes are harmless in a conjunction. Assign the diagonal
of the processor-pair matrix to any existing link at the processor. -/
private def fan (hr : 2 ≤ R) (u v : Fin R) : Link R :=
  if h : u < v then ⟨(u, v), h⟩ else if h : v < u then ⟨(v, u), h⟩
  else if h : u.val = 0 then ⟨(u, ⟨1, by omega⟩), by change u.val < 1; omega⟩
  else ⟨(⟨0, by omega⟩, u), by change 0 < u.val; omega⟩

private theorem fan_sees (hr : 2 ≤ R) (u v : Fin R) : sees u (fan hr u v) := by
  unfold fan
  split_ifs <;> simp [sees]

private theorem fan_covers (hr : 2 ≤ R) (u : Fin R) (p : Link R) (hu : sees u p) :
    ∃ v, fan hr u v = p := by
  rcases hu with rfl|rfl
  · exact ⟨p.val.2, by simp [fan, p.property]⟩
  · exact ⟨p.val.1, by simp [fan, p.property, p.property.not_gt]⟩

private theorem exists_lanes (hr : 2 ≤ R) (hn : 64 * R ^ 2 ≤ N) (hw : N ≤ 2 ^ w) :
    ∃ f : B w → Fin R × Fin (N / (4 * R)), Function.Surjective f := by
  have hc : R * (N / (4 * R)) ≤ 2 ^ w := by
    rw [← Nat.div_div_eq_div_mul]
    exact (Nat.mul_div_le ..).trans ((Nat.div_le_self ..).trans hw)
  have h : 0 < N / (4 * R) := Nat.div_pos (by nlinarith) (by omega)
  let _ : NeZero (R * (N / (4 * R))) := ⟨by positivity⟩
  refine ⟨fun i => finProdFinEquiv.symm (Fin.ofNat _ i.val), fun p => ?_⟩
  refine ⟨Fin.castLE hc (finProdFinEquiv p), ?_⟩
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (Nat.mod_eq_of_lt (finProdFinEquiv p).isLt)

/-- The fixed lane index specifies a peer and a byte. A small matrix
indexed by the worker and peer supplies link-specific metadata. -/
theorem relay_lanes [NeZero R] {u : S → Fin R} (hr : 2 ≤ R)
    (hn : 64 * R ^ 2 ≤ N) (hw : N ≤ 2 ^ w) (hu : packed F inp (fun s (_ : B w) => (u s).val) c) :
    ∃ p : S → B w → Slot R N,
      (∀ s i, sees (u s) (p s i).1) ∧ (∀ s t, sees (u s) t.1 → ∃ i, p s i = t) ∧
      packed F inp (fun s i => (sender (p s i)).val) (c + 64) ∧
      packed F inp (fun s i => (relay (p s i)).val) (c + 64) ∧
      packed F inp (fun s i => (p s i).2.val / 2) (c + 64) ∧
      packed F inp (fun s i => (p s i).1.val.1.val) (c + 64) ∧
      packed F inp (fun s i => (address (p s i)).val) (c + 64) := by
  obtain ⟨f, hf⟩ := exists_lanes hr hn hw
  let p (s : S) (i : B w) : Slot R N := (fan hr (u s) (f i).1, (f i).2)
  have hmeta (g : Link R → ℕ) : packed F inp (fun s i => g (p s i).1) (c + 32) := by
    have hg : packed F inp (matrix w (fun _ a b => g (fan hr a b))) (c + 2) :=
      const F inp (fun j => g (fan hr (atPair R j).1 (atPair R j).2)) hu.width
    exact entry (by omega) hg (hu.mono (by omega)) (const F inp (fun j => (f j).1.val) hu.width)
  have lo := hmeta (fun p => p.val.1.val)
  have hi := hmeta (fun p => p.val.2.val)
  have bit := const F inp (fun i => (f i).2.val % 2) hu.width
  have zero := const F inp (fun _ => 0) hu.width
  have hbit : fits (fun (_ : S) i => (f i).2.val % 2) := by
    intro s i
    have := Nat.le_pow (a := R) (by decide : 0 < 2)
    dsimp; omega
  have hz : fits (fun (_ : S) (_ : B w) => 0) := fun _ _ => Nat.two_pow_pos w
  refine ⟨p, fun s i => fan_sees hr _ _, ?_, ?_, ?_,
    (const F inp (fun i => (f i).2.val / 2) hu.width).mono (by omega), lo.mono (by omega), ?_⟩
  · intro s t ht
    obtain ⟨v, hv⟩ := fan_covers hr _ _ ht
    obtain ⟨i, he⟩ := hf (v, t.2)
    exact ⟨i, by simp [p, he, hv]⟩
  · convert (bit.choose_eq zero lo hi hbit hz).mono (n := c + 64) (by omega) using 1
    funext s i
    unfold sender p
    split <;> rfl
  · convert (bit.choose_eq zero hi lo hbit hz).mono (n := c + 64) (by omega) using 1
    funext s i
    unfold relay p
    split <;> rfl
  · have hp := hmeta (fun p => N / (4 * R) * (p.val.1 + p.val.2).val)
    exact ((const F inp (fun i => (f i).2.val) hu.width).add hp).mono (by omega)

end Unification.OmegaNetworks.Processor.Vector.packed
end

/-! # Reading the incident bits of numbered channels -/

noncomputable section
namespace Unification.OmegaNetworks.Processor
open Diagonal
variable {R N : ℕ}

def routeAddress (N : ℕ) (q : Fin R → Fin R → ℕ) (u a b : Fin R) (k : ℕ) :=
  Links.endAddress R N u.val a.val b.val k (Links.skip q a b) (Links.skip q b a)

private theorem symmetric (q : Fin R → Fin R → ℕ) (u a b : Fin R) (k : ℕ)
    (hne : a ≠ b) (hu : a = u ∨ b = u) :
    routeAddress N q u a b k = routeAddress N q u b a k := by
  unfold routeAddress Links.endAddress
  have hab : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rcases hu with rfl | rfl
  · simp only [hab, ite_false, ite_true]
  · simp only [hab.symm, ite_false, ite_true]

namespace Channels

variable {E J : Type} {src dst : E → Fin R} [Fintype E] [Fintype J] [LinearOrder J]
  (c : Channels src dst J)

omit [Fintype E] [Fintype J] [LinearOrder J] in
theorem widthAt_symm (u v : Fin R) : c.widthAt u v = c.widthAt v u := by
  funext j
  simp only [widthAt, or_comm]

def address (e : E) :=
  start (c.widthAt (src e) (dst e)) (c.label e).1 + (c.label e).2.val

theorem token_address (e : E) (he : src e ≠ dst e) :
    (Links.token src dst c.serial e he).2.val = c.address e := by
  unfold Links.token address
  by_cases h : src e < dst e
  · rw [dite_eq_left h]
    exact c.serial_value _
  · rw [dite_eq_right h, widthAt_symm c (src e) (dst e)]
    exact c.serial_value _

theorem location_eq (hq : ∀ u, ∑ v, Links.count src dst u v ≤ N / 64)
    (hn : 64 * R ^ 2 ≤ N) (u : Fin R) (e : E) (he : src e ≠ dst e) (hu : src e = u ∨ dst e = u) :
    (Links.location src dst c.serial hq hn u e he hu).val =
      routeAddress N (Links.count src dst) u (src e) (dst e) (c.address e) := by
  unfold Links.location
  rw [Links.endpoint_address, token_address]
  unfold Links.token
  split
  · rfl
  · exact (symmetric _ u _ _ _ he hu).symm

end Channels

namespace Vector.packed

open Coloring
variable {F S : Type} [Field F] {w c : ℕ} {U : Coloring.Format} [NeZero R]
  {inp : S → U.obj} {q : S → Fin R → Fin R → ℕ} {u a b : S → B w → Fin R}
  {k x : Array S w}

theorem read_channel (hr : 2 ≤ R) (hw : R ^ 2 ≤ 2 ^ w)
    (hs : packed F inp (matrix w (fun s => Links.skip (q s))) c)
    (hu : packed F inp (fun s i => (u s i).val) c)
    (ha : packed F inp (fun s i => (a s i).val) c)
    (hb : packed F inp (fun s i => (b s i).val) c)
    (hk : packed F inp k c) (hx : packed F inp x c)
    (hf : ∀ s u v, Links.skip (q s) u v < 2 ^ w) (hfit : fits k) :
    packed F inp (fun s i => x s (Fin.ofNat (2 ^ w)
      (routeAddress N (q s) (u s i) (a s i) (b s i) (k s i)))) (c + 168) := by
  have hle : 2 * R ≤ 2 ^ w := (by nlinarith : 2 * R ≤ R ^ 2) |>.trans hw
  have hu' : fits (fun s i => (u s i).val) := fun s i => (u s i).isLt.trans_le (by omega)
  have hm : c ≤ c + 30 := by omega
  have ht := end_address (N := N) (NeZero.pos R) hle (hu.mono hm) (ha.mono hm) (hb.mono hm)
    (hk.mono hm) (entry hw hs ha hb) (entry hw hs hb ha)
    hu' (fun _ _ => Fin.isLt _) (fun _ _ => Fin.isLt _) hfit (fun _ _ => hf _ _ _) (fun _ _ => hf _ _ _)
  exact (hx.lookup ht).mono (by omega)

end Vector.packed
end Unification.OmegaNetworks.Processor
end

section
/-! # Prefix offsets in the physical relay schedule -/

namespace Unification.OmegaNetworks.Processor.Vector

open Install Diagonal.Links
variable {F S I : Type} [Field F] [Fintype I] {R w c : ℕ} [NeZero R]
  {inp : S → I → Bool} {q : S → Fin R → Fin R → ℕ}

private theorem size_bound (hw : R ^ 5 ≤ 2 ^ w) (hi : Fintype.card I ≤ 2 ^ w * (100 + w) ^ c) :
    Fintype.card I + 4 * 2 ^ w * w + Fintype.card (Pair R) * w +
      (2 ^ w * (100 + w) ^ (c + 12) + 3 * Fintype.card (Pair R) * w + 100000 * R ^ 5 * (w + 1)) ≤
        2 ^ w * (100 + w) ^ (c + 13) := by
  have hp : Fintype.card (Pair R) ≤ 2 ^ w := by
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_two]
    exact (Nat.pow_le_pow_right (NeZero.pos R) (by decide : 2 ≤ 5)).trans hw
  have he (j : ℕ) (hj : j ≤ c + 12) : (100 + w) ^ j ≤ (100 + w) ^ (c + 12) :=
    Nat.pow_le_pow_right (by omega) hj
  have h₁ := he c (by omega)
  have h₂ : 100008 * (w + 1) ≤ (100 + w) ^ (c + 12) :=
    le_trans (by ring_nf; omega) (he 4 (by omega))
  calc
    _ ≤ 2 ^ w * (100 + w) ^ c + 4 * 2 ^ w * w + 2 ^ w * w +
      (2 ^ w * (100 + w) ^ (c + 12) + 3 * 2 ^ w * w + 100000 * 2 ^ w * (w + 1)) := by gcongr
    _ ≤ 2 ^ w * ((100 + w) ^ c + (100 + w) ^ (c + 12) + 100008 * (w + 1)) := by ring_nf; omega
    _ ≤ 2 ^ w * ((100 + w) ^ (c + 12) * 3) := by
      have H (a b c : ℕ) (ha : a ≤ b) (hc : c ≤ b) : a + b + c ≤ b * 3 := by omega
      exact Nat.mul_le_mul_left _ (H _ _ _ h₁ h₂)
    _ ≤ _ := by rw [show c + 13 = (c + 12) + 1 by omega, pow_succ (100 + w) (c + 12)]; gcongr; omega

theorem packed.skip (h : packed (U := raw I) F inp (matrix w q) c)
    (hsize : R ^ 5 ≤ 2 ^ w) (hbound : ∀ s u v, q s u v + 1 < 2 ^ w) :
    packed (U := raw I) F inp (matrix w (fun s => Diagonal.Links.skip (q s))) (c + 13) := by
  have ht : R ^ 2 ≤ 2 ^ w := (Nat.pow_le_pow_right (NeZero.pos R) (by decide : 2 ≤ 5)).trans hsize
  have hx : fits (matrix w q) := fun s _ => (Nat.lt_succ_self _).trans (hbound s _ _)
  have hu := h.unary hx (fun k => k / R + 1)
  obtain ⟨g, hg, he⟩ := hu.unpack (index (R := R) w)
  have ho (s : S) (p : Pair R) (k) : g (inp s) (p, k) = digits w (q s p.1 p.2 / R + 1) k := by
    simpa only [matrix, pair_index ht, raw, Equiv.refl_apply] using he s p k
  have hv := hg.comp (prefixWords_net (F := F) (R := R) (w := w))
  apply packed.reshape _ (atPair R) hv (size_bound hsize h.width)
  intro s j b
  change digits w (prefixWords (g (inp s)) (atPair R j)) b = _
  rw [prefixWords_eq _ _ _ (ho s) (fun p => by
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.div_le_self _ _) 1) (hbound s p.1 p.2))]
  rfl

end Unification.OmegaNetworks.Processor.Vector
end

/-!
# Numbering encoded records

A static partition names each record by a key and a row number.
The two endpoints and number of transmitted bits may depend on the
public report, but are shared by all rows with a given key.
-/

noncomputable section
namespace Unification.OmegaNetworks.Processor

open Diagonal Classical Finset
variable {R : ℕ} {E J : Type} {src dst : E → Fin R} {size : E → ℕ}

structure Records (E J : Type) where
  length : J → ℕ
  row : E ≃ (Σ j, Fin (length j))

namespace Records

variable (p : Records E J)

def key (e : E) := (p.row e).1
def index (e : E) := (p.row e).2.val

theorem index_lt (e : E) : p.index e < p.length (p.key e) := (p.row e).2.isLt

private theorem unique {e e' : E} (h : p.key e = p.key e') (hi : p.index e = p.index e') :
    e = e' := by
  apply p.row.injective
  unfold key at h
  unfold index at hi
  generalize p.row e = a, p.row e' = b at *
  rcases a with ⟨a, i⟩
  rcases b with ⟨b, j⟩
  change a = b at h
  subst b
  rw [show i = j from Fin.ext hi]

structure Routing (src dst : E → Fin R) (size : E → ℕ) where
  fromKey : J → Fin R
  toKey : J → Fin R
  bits : J → ℕ
  atSrc : ∀ e, fromKey (p.key e) = src e
  atDst : ∀ e, toKey (p.key e) = dst e
  atSize : ∀ e, bits (p.key e) = size e

namespace Routing
variable {p} (s : p.Routing src dst size)

def width (j : J) := if s.fromKey j = s.toKey j then 0 else p.length j * s.bits j

def digit (e : Encoded.Bits src dst size) := p.index e.1.val * size e.1.val + e.2.val

private def label (e : Encoded.Bits src dst size) : Σ j, Fin (s.width j) :=
  ⟨p.key e.1.val, ⟨digit (p := p) e, by
    rw [width, s.atSrc, s.atDst, ite_eq_right e.1.property, s.atSize]
    exact (Nat.add_lt_add_left e.2.isLt _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (p.index_lt _))⟩⟩

private theorem digit_unique {u v a b w : ℕ} (ha : a < w) (hb : b < w)
    (he : u * w + a = v * w + b) : u = v ∧ a = b := by
  have h : a = b := by
    have hh := congrArg (fun x => x % w) he
    simpa [Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hh
  refine ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < w) (by omega), h⟩

private theorem label_injective : Function.Injective s.label := by
  rintro ⟨⟨e, he⟩, i⟩ ⟨⟨f, hf⟩, j⟩ h
  have hk := congrArg Sigma.fst h
  change p.key e = p.key f at hk
  have hw : size e = size f := by rw [← s.atSize, ← s.atSize, hk]
  have hn := congrArg (fun z => z.2.val) h
  change p.index e * size e + i.val = p.index f * size f + j.val at hn
  obtain ⟨hl, hj⟩ := digit_unique i.isLt (j.isLt.trans_eq hw.symm) (by simpa only [hw] using hn)
  have heq := p.unique hk hl
  subst f
  rw [show i = j from Fin.ext hj]

variable [Fintype E] [Fintype J]

private theorem same_count :
    Fintype.card (Encoded.Bits src dst size) = Fintype.card (Σ j, Fin (s.width j)) := by
  simp only [Encoded.Bits, Fintype.card_sigma, Fintype.card_fin]
  rw [← sum_subtype (univ.filter (fun i => src i ≠ dst i))
    (p := fun e => src e ≠ dst e) (by simp) size, sum_filter]
  simp_rw [← s.atSrc, ← s.atDst, ← s.atSize]
  rw [← p.row.symm.sum_comp, Fintype.sum_sigma]
  unfold key
  simp only [Equiv.apply_symm_apply]
  apply sum_congr rfl
  intro j _
  by_cases he : s.fromKey j = s.toKey j <;> simp [width, he]

def channels : Channels (Encoded.left src dst size) (Encoded.right src dst size) J where
  width := s.width
  left := s.fromKey
  right := s.toKey
  label := Equiv.ofBijective s.label ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨s.label_injective, s.same_count⟩)
  src_eq _ := (s.atSrc _).symm
  dst_eq _ := (s.atDst _).symm

theorem channels_index (e : Encoded.Bits src dst size) :
    (s.channels.label e).2.val = p.index e.1.val * size e.1.val + e.2.val := rfl

theorem channels_key (e : Encoded.Bits src dst size) :
    (s.channels.label e).1 = p.key e.1.val := rfl

end Routing
end Records
end Unification.OmegaNetworks.Processor
end

/-! # Computing group membership and channel lengths from the public report -/

noncomputable section
namespace Unification.OmegaNetworks.Diagonal.Expansion
open Classical Processor Install Finset
variable {F : Type} [Field F] {n h r d : ℕ} (A : Expansion F n h)

def chargeBits (i : Fin n) (z : A.I) := A.cross z i + Nat.clog 2 (Fintype.card A.I)

def mass (i : Fin n) (g : Fin r) : Form (Class r × A.I) :=
  ⟨fun z => 256 * ((if z.1.1 = g then A.chargeBits i z.2 else 0) +
    (if z.1.2.1 = g then A.chargeBits i z.2 else 0)), 0⟩

def groupFlags (N : ℕ) (i : Fin n) (x : A.CountBit r d → Bool) (g : Fin r) :=
  decide (N < (A.mass i g).value x)

theorem groupFlags_report (N : ℕ) (R : A.Report r d) (g : Fin r) :
    A.groupFlags N R.1 (A.countBits R) g = true ↔ g ∈ A.reportGroups N R := by
  have he (z : Class r × A.I) : number (fun i => A.countBits R (z, i)) = (R.2 z).val :=
    A.cnt_countBits R z
  simp only [groupFlags, decide_eq_true_eq, mass, Form.value, linear, add_zero, he,
    reportGroups, mem_filter, mem_univ, true_and, total, chargeBits, mul_sum, mul_left_comm]

def classForm (i : Fin n) (c : Class r) : Form (Class r × A.I) :=
  ⟨fun z => if z.1 = c then A.chargeBits i z.2 else 0, 0⟩

theorem classForm_report (R : A.Report r d) (c : Class r) :
    (A.classForm R.1 c).value (A.countBits R) = A.classWidth R c := by
  have he (z : Class r × A.I) : number (fun i => A.countBits R (z, i)) = (R.2 z).val :=
    A.cnt_countBits R z
  simp only [classForm, Form.value, linear, add_zero, he]
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, chargeBits, classWidth]

def flagCost (r d w : ℕ) := (1 + r) * 100000 * (1 + Fintype.card (A.CountBit r d)) * (1 + w)

theorem groupFlags_net {N w M : ℕ} (i : Fin n)
    (hc : ∀ z, A.chargeBits i z ≤ M) (hN : N < 2 ^ w)
    (hv : Fintype.card (Class r × A.I) * (2 ^ registerWidth n r d * (512 * M)) < 2 ^ w) :
    BNet F (A.groupFlags (d := d) (r := r) N i) (A.flagCost r d w) := by
  let n₀ : Form (Class r × A.I) := ⟨fun _ => 0, N⟩
  have hn (x : A.CountBit r d → Bool) : n₀.value x = N := by simp [n₀, Form.value, linear]
  have hm (g : Fin r) (x : A.CountBit r d → Bool) : (A.mass i g).value x < 2 ^ w := by
    apply lt_of_le_of_lt _ hv
    apply linear_le
    intro z
    have h := hc z.2
    simp only [mass]
    split_ifs <;> omega
  let k := 90000 * (1 + Fintype.card (A.CountBit r d)) * (1 + w)
  have hg (g : Fin r) : BNet F (fun (x : A.CountBit r d → Bool) (_ : Unit) =>
      A.groupFlags N i x g) k := by
    have he := n₀.compare F (A.mass i g) w (registerWidth n r d) (fun x => by rwa [hn]) (hm g)
    simp only [hn] at he
    unfold k
    rw [Fintype.card_prod, Fintype.card_fin]
    exact he
  have hp := (BNet.collect _ hg).rename (.refl _) (Equiv.prodUnique _ Unit)
  apply hp.mono
  rw [Fintype.card_fin]
  unfold k flagCost
  ring_nf
  omega

end Unification.OmegaNetworks.Diagonal.Expansion
end

/-!
# Fixed classes of processor symbols

The only classes with variable-length rows are the singleton selector
classes. Literal rows use a numbering that is independent of the
processor. Slot rows use the packet repetition and bit index.
-/

noncomputable section
namespace Unification.OmegaNetworks.Processor

open Diagonal Spectral Classical
namespace Records

variable {A B I J : Type}

def partition [Fintype A] [DecidableEq I] (f : A → I) : Records A I where
  length i := multiplicity f i
  row := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight (fun _ => Fintype.equivFin _))

def indexed (p : Records A I) (J : Type) : Records (J × A) (J × I) where
  length t := p.length t.2
  row :=
    ((Equiv.refl J).prodCongr p.row).trans
      ⟨fun t => ⟨(t.1, t.2.1), t.2.2⟩, fun q => (q.1.1, ⟨q.1.2, q.2⟩), fun _ => rfl, fun _ => rfl⟩

def union (p : Records A I) (q : Records B J) : Records (A ⊕ B) (I ⊕ J) where
  length := Sum.elim p.length q.length
  row := (p.row.sumCongr q.row).trans
    (Equiv.sumSigmaDistrib (fun k => Fin (Sum.elim p.length q.length k))).symm

def uniform {w : ℕ} (e : A ≃ I × Fin w) : Records A I where
  length _ := w
  row := e.trans (Equiv.sigmaEquivProd _ _).symm

end Records

abbrev Name (n r : ℕ) := ((Fin (3 * r) × Label n r) ⊕ Label n r) ⊕
  (Template n r × Cube n × Bool) ⊕ Class r

variable {F : Type} [Field F] {N l n r h t : ℕ}

private def slotRows : Position n r t h × Bool ≃ (Template n r × Cube n × Bool) × Fin (t * h) where
  toFun a := ((a.1.1.1, a.1.2.1, a.2), finProdFinEquiv (a.1.1.2, a.1.2.2))
  invFun p := (((p.1.1, (finProdFinEquiv.symm p.2).1), p.1.2.1, (finProdFinEquiv.symm p.2).2), p.1.2.2)
  left_inv _ := by simp only [Equiv.symm_apply_apply]
  right_inv _ := by simp only [Prod.mk.eta, Equiv.apply_symm_apply]

variable (fa : Machine.Ports N l l → Label n r)

def records (h t : ℕ) : Records (Pin N l l r ⊕ Expansion.Edge n r t h) (Name n r) :=
  let lit := (Records.partition (fun i => fa (.inl i))).indexed (Fin (3 * r))
  let privatePins := Records.partition (fun q => fa (Pin.position (.inr q)))
  let pos := Records.uniform (slotRows (n := n) (r := r) (t := t) (h := h))
  let sel := Records.uniform (Equiv.prodUnique (Class r) (Fin 1)).symm
  (lit.union privatePins).union (pos.union sel)

theorem name_card (n r : ℕ) :
    Fintype.card (Name n r) = 3 * r * r ^ n + r ^ n + (r ^ n) ^ 2 * 2 ^ n * 2 + r ^ 3 := by
  simp [Name]
  ring

def descriptor (A : Expansion F n h) (hn : 2 ≤ n) (N : ℕ) (R : A.Report r t) :
    Name n r → Worker r × Worker r × ℕ
  | .inl (.inl (u, z)) => ((Worker.index r).symm u, A.owner hn N R z, 1)
  | .inl (.inr z) => (A.owner hn N R z, A.owner hn N R z, 1)
  | .inr (.inl (p, x, b)) =>
    let c := (group p R.1 false, group p R.1 true, group p (other hn R.1) false)
    let v := A.owner hn N R (corner p (if b then Cube.flip Finset.univ x else x))
    (v, if A.shared N R c then v else .packet c.2.2, 1)
  | .inr (.inr c) => (A.src hn N R (.inr c), A.dst hn N R (.inr c), A.classWidth R c)

def grouping (A : Expansion F n h) (hn : 2 ≤ n) (R : A.Report r t) :
    let f := A.owner hn N R ∘ fa
    (records fa h t).Routing (A.extraSrc hn N R (Worker.index r) (Pin.src f))
      (A.extraDst hn N R (Worker.index r) (Pin.dst f)) (A.extraSize R) where
  fromKey j := Worker.index r (descriptor A hn N R j).1
  toKey j := Worker.index r (descriptor A hn N R j).2.1
  bits j := (descriptor A hn N R j).2.2
  atSrc := by rintro ((⟨u, i⟩|q)|⟨p, x⟩|c) <;> rfl
  atDst := by rintro ((⟨u, i⟩|q)|⟨p, x⟩|c) <;> rfl
  atSize := by rintro ((⟨u, i⟩|q)|⟨p, x⟩|c) <;> rfl

end Unification.OmegaNetworks.Processor
end

section
/-! # Endpoints from at most three group flags -/

namespace Unification.OmegaNetworks.Processor

open Install Diagonal Spectral
variable {n r : ℕ} (hn : 2 ≤ n) (i : Fin n) (mask : Fin r → Bool)

private def home (z : Label n r) : Worker r :=
  if mask (z i) then .station (z (other hn i)) else .home (z i)

def pairOf : Name n r → Worker r × Worker r
  | .inl (.inl (u, z)) => ((Worker.index r).symm u, home hn i mask z)
  | .inl (.inr z) => (home hn i mask z, home hn i mask z)
  | .inr (.inl (p, x, b)) =>
    let v := home hn i mask (corner p (if b then Cube.flip Finset.univ x else x))
    (v, if mask (p.1 i) = false ∧ mask (p.2 i) = false then v else .packet (p.1 (other hn i)))
  | .inr (.inr c) =>
    if mask c.1 = false ∧ mask c.2.1 = false then (.home c.1, .home c.2.1)
    else (.packet c.2.2, .packet c.2.2)

theorem support (k : Name n r) :
    ∃ S : Finset (Fin r), S.card ≤ 3 ∧ ∀ a b,
      (∀ j ∈ S, a j = b j) → pairOf hn i a k = pairOf hn i b k := by
  rcases k with (⟨u, z⟩|z)|⟨p, x, s⟩|c
  · exact ⟨{z i}, by simp, fun a b h => by simp only [pairOf, home, h (z i) (by simp)]⟩
  · exact ⟨{z i}, by simp, fun a b h => by simp only [pairOf, home, h (z i) (by simp)]⟩
  · let t := corner p (if s then Cube.flip Finset.univ x else x) i
    refine ⟨{t, p.1 i, p.2 i}, Finset.card_le_three, fun a b h => ?_⟩
    have ht := h t (by simp)
    unfold t at ht
    simp only [pairOf, home, ht, h (p.1 i) (by simp), h (p.2 i) (by simp)]
  · exact ⟨{c.1, c.2.1}, Finset.card_le_two.trans (by decide),
      fun a b h => by simp only [pairOf, h c.1 (by simp), h c.2.1 (by simp)]⟩

theorem endpoint_net (F : Type) [Field F] (k : Name n r) (f : Worker r × Worker r → Bool) :
    BNet F (fun t (_ : Unit) => f (pairOf hn i t k)) (r + 134) := by
  obtain ⟨S, hS, h⟩ := support hn i k
  have hd : Depends (fun t (_ : Unit) => f (pairOf hn i t k)) 3 :=
    fun _ => ⟨S, hS, fun x y he => congrArg f (h x y he)⟩
  simpa [localCost] using hd.bnet F

variable {F : Type} [Field F] {h d : ℕ} (A : Expansion F n h) (N : ℕ)

theorem pairOf_report (R : A.Report r d) (j : Name n r) :
    pairOf hn R.1 (A.groupFlags N R.1 (A.countBits R)) j =
      ((descriptor A hn N R j).1, (descriptor A hn N R j).2.1) := by
  have hf (g : Fin r) : A.groupFlags N R.1 (A.countBits R) g = false ↔ g ∉ A.reportGroups N R := by
    rw [← A.groupFlags_report]
    simp
  rcases j with (⟨u, z⟩|z)|⟨p, x, b⟩|c
  · simp only [pairOf, descriptor, home, Expansion.owner, A.groupFlags_report]
  · simp only [pairOf, descriptor, home, Expansion.owner, A.groupFlags_report]
  · simp only [pairOf, descriptor, home, Expansion.owner, A.groupFlags_report, hf, Expansion.shared,
      decide_eq_true_eq, group, Bool.false_eq_true, ite_false, ite_true]
  · simp only [pairOf, descriptor, Expansion.src, Expansion.dst, Expansion.shared, hf, decide_eq_true_eq]
    split <;> rfl

end Unification.OmegaNetworks.Processor
end

/-! # Computing prefix lengths for the relay schedule -/

noncomputable section
namespace Unification.OmegaNetworks.Processor
open Classical Diagonal Install

variable {F : Type} [Field F] {N l n h r d : ℕ}
  (A : Expansion F n h) (hn : 2 ≤ n) (fa : Machine.Ports N l l → Label n r)

private def selectLink (u v : Fin (3 * r)) (e : Worker r × Worker r) :=
  let a := Worker.index r e.1
  let b := Worker.index r e.2
  decide (a ≠ b ∧ (a = u ∧ b = v ∨ a = v ∧ b = u))

def capacity (d : ℕ) (i : Fin n) (p : Name n r) : Form (Class r × A.I) :=
  match p with
  | .inr (.inr c) => A.classForm i c
  | _ => ⟨fun _ => 0, (records fa h d).length p⟩

def bandwidth (i : Fin n) (p : Name n r) (u v : Fin (3 * r)) (x : A.CountBit r d → Bool) :=
  if selectLink u v (pairOf hn i (A.groupFlags N i x) p)
    then (capacity A fa d i p).value x else 0

private theorem capacity_eq (p : Name n r) (R : A.Report r d) :
    (capacity A fa d R.1 p).value (A.countBits R) =
      (records fa h d).length p * (descriptor A hn N R p).2.2 := by
  rcases p with (⟨u, z⟩|z)|⟨q, x, b⟩|c
  all_goals simp only [capacity, descriptor]
  · simp [Form.value, linear]
  · simp [Form.value, linear]
  · simp [Form.value, linear]
  · change _ = 1 * A.classWidth R c
    rw [one_mul, A.classForm_report]

theorem bandwidth_eq (p : Name n r) (R : A.Report r d) (u v : Fin (3 * r)) :
    bandwidth A hn fa R.1 p u v (A.countBits R) = (grouping fa A hn R).channels.widthAt u v p := by
  rw [bandwidth, pairOf_report, capacity_eq A hn fa]
  unfold Channels.widthAt selectLink
  let s := grouping fa A hn R
  let a := s.fromKey p
  let b := s.toKey p
  let W := (records fa h d).length p * s.bits p
  change (if decide (a ≠ b ∧ (a = u ∧ b = v ∨ a = v ∧ b = u)) then W else 0) =
    if a = u ∧ b = v ∨ a = v ∧ b = u then (if a = b then 0 else W) else 0
  by_cases he : a = b <;> simp [he]

variable {A hn fa} {v w : ℕ} {i : Fin n}

theorem bandwidth_net
    (hg : BNet F (A.groupFlags (r := r) (d := d) N i) v) (p : Name n r) (x y : Fin (3 * r)) :
    Register F w (bandwidth (d := d) A hn fa i p x y)
      (v + r + 50000 * (1 + Fintype.card (A.CountBit r d)) * (1 + w)) := by
  have he := hg.comp (endpoint_net hn i F p (selectLink x y))
  have hc := (capacity A fa d i p).net F w (Expansion.registerWidth n r d)
  apply (Register.mask he hc).mono
  have hw : Fintype.card (A.CountBit r d) = Fintype.card (Class r × A.I) * Expansion.registerWidth n r d :=
    (Fintype.card_prod _ _).trans (congrArg _ (Fintype.card_fin _))
  rw [← hw]
  ring_nf
  omega

end Unification.OmegaNetworks.Processor
end

/-! # Computing every total and every starting position in the channel numbering -/

noncomputable section
namespace Unification.OmegaNetworks.Processor
open Classical Diagonal Install Finset

variable {F : Type} [Field F] {N l n h r d : ℕ} [ord : LinearOrder (Name n r)]
  (A : Expansion F n h) (hn : 2 ≤ n) (fa : Machine.Ports N l l → Label n r)

abbrev Query (n r : ℕ) := Fin (3 * r) × Fin (3 * r) × Option (Name n r)

def addressSum (i : Fin n) (p : Query n r) (x : A.CountBit r d → Bool) :=
  ∑ j, if p.2.2.elim True (@LT.lt _ ord.toLT j) then bandwidth A hn fa i j p.1 p.2.1 x else 0

theorem addressSum_total (R : A.Report r d) (u v : Fin (3 * r)) :
    addressSum A hn fa R.1 (u, v, none) (A.countBits R) =
      ∑ j, (grouping fa A hn R).channels.widthAt u v j := by
  simp only [addressSum, Option.elim_none, ite_true, bandwidth_eq]

theorem addressSum_start (R : A.Report r d) (u v : Fin (3 * r)) (p : Name n r) :
    addressSum A hn fa R.1 (u, v, some p) (A.countBits R) =
      start ((grouping fa A hn R).channels.widthAt u v) p := by
  simp only [addressSum, Option.elim_some, bandwidth_eq, start, sum_filter]

def addresses (w : ℕ) (i : Fin n) (x : A.CountBit r d → Bool)
    (j : Query n r × slots (word w)) := digits w (addressSum A hn fa i j.1 x) j.2

def addressCost (A : Expansion F n h) (r d w v : ℕ) :=
  Fintype.card (A.CountBit r d) + Fintype.card (Query n r) *
    (2 * Fintype.card (A.CountBit r d) + (1 + Fintype.card (Name n r)) *
      (v + r + 60000 * (1 + Fintype.card (A.CountBit r d)) * (1 + w)))

variable {A hn fa} {v w : ℕ} {i : Fin n}

theorem addresses_net (hg : BNet F (A.groupFlags (r := r) (d := d) N i) v) :
    BNet F (addresses (d := d) A hn fa w i) (addressCost A r d w v) := by
  let c := v + r + 50000 * (1 + Fintype.card (A.CountBit r d)) * (1 + w)
  have ht (p : Query n r) (j : Name n r) :
      Register F w (fun x => if p.2.2.elim True (@LT.lt _ ord.toLT j) then
        bandwidth (d := d) A hn fa i j p.1 p.2.1 x else 0) c := by
    by_cases he : p.2.2.elim True (@LT.lt _ ord.toLT j)
    · simp only [ite_eq_left he]
      exact bandwidth_net hg _ _ _
    · simp only [ite_eq_right he]
      refine (Register.const 0).mono ?_
      unfold c
      ring_nf
      omega
  have hp (p : Query n r) : Register F w (addressSum (d := d) A hn fa i p)
      ((1 + Fintype.card (Name n r)) * (v + r + 60000 * (1 + Fintype.card (A.CountBit r d)) * (1 + w))) := by
    refine (Register.sum _ (ht p)).mono (Nat.mul_le_mul_left _ ?_)
    unfold c
    ring_nf
    omega
  exact BNet.collect _ hp

end Unification.OmegaNetworks.Processor
end

section
/-! # Uniform size bounds for all pair lengths and channel offsets -/

namespace Unification.OmegaNetworks.Processor
open Diagonal Install

variable {F : Type} [Field F] {N l n h r d w : ℕ} (A : Expansion F n h)

private theorem address_bound (hn : 2 ≤ n) (hw : 100000000 ≤ w)
    (hr : 0 < r) (hc : 2 ^ n ≤ w) (hI : Fintype.card A.I ≤ w)
    (hd : Expansion.registerWidth n r d ≤ w * 8) :
    addressCost A r d w (A.flagCost r d (w * 14)) ≤ r ^ (16 * n) * w ^ 48 := by
  let T := r ^ (2 * n) * w ^ 6
  have hp (i : ℕ) (hi : i ≤ 2 * n) : r ^ i ≤ r ^ (2 * n) := Nat.pow_le_pow_right hr hi
  have hrr : 1 ≤ r ^ (2 * n) := by simpa using hp 0 (by omega)
  have ht : 4 ≤ T := le_trans (show 4 ≤ w ^ 6 from le_trans (by omega) (Nat.le_pow (by decide)))
    (Nat.le_mul_of_pos_left _ hrr)
  have hword : 1 + w ≤ T := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ hrr)
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < w) (by decide : 2 ≤ 6))
    nlinarith
  have hname : 1 + Fintype.card (Name n r) ≤ T := by
    rw [name_card, ← pow_mul, show n * 2 = 2 * n by ring]
    have h₁ : r * r ^ n ≤ r ^ (2 * n) := by rw [← pow_succ']; apply hp; omega
    have h₂ := hp n (by omega)
    have h₃ := hp 3 (by omega)
    have h₄ := Nat.mul_le_mul_left (r ^ (2 * n)) hc
    refine le_trans (b := r ^ (2 * n) * (6 + 2 * w)) (by nlinarith only [h₁, h₂, h₃, h₄, hrr]) ?_
    exact Nat.mul_le_mul_left _ (le_trans (by nlinarith)
      (Nat.pow_le_pow_right (by omega : 0 < w) (by decide : 2 ≤ 6)))
  have hinput : 1 + Fintype.card (A.CountBit r d) ≤ 9 * r ^ 3 * w ^ 2 := by
    have he : Fintype.card (A.CountBit r d) = r ^ 3 * Fintype.card A.I * Expansion.registerWidth n r d := by
      simp only [Expansion.CountBit, Fintype.card_prod, Fintype.card_fin, Expansion.registerWidth]
      ring
    rw [he]
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (r ^ 3) hI) hd
    have hz : 0 < r ^ 3 * w ^ 2 := by positivity
    nlinarith only [hm, hz]
  have hflag : A.flagCost r d (w * 14) ≤ T := by
    unfold Expansion.flagCost
    calc
      _ ≤ (2 * r) * 100000 * (9 * r ^ 3 * w ^ 2) * (15 * w) := by gcongr <;> omega
      _ = r ^ 4 * (27000000 * w ^ 3) := by ring
      _ ≤ r ^ (2 * n) * w ^ 4 := by
        apply Nat.mul_le_mul (hp 4 (by omega))
        rw [show w ^ 4 = w * w ^ 3 by ring]
        gcongr
        omega
      _ ≤ T := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hdata : 1 + Fintype.card (A.CountBit r d) ≤ T := by
    apply le_trans _ hflag
    unfold Expansion.flagCost
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hpair : (3 * r) ^ 2 ≤ T := by
    rw [show (3 * r) ^ 2 = r ^ 2 * 9 by ring]
    exact Nat.mul_le_mul (hp 2 (by omega)) (le_trans (by omega) (Nat.le_pow (by decide)))
  have hquery : Fintype.card (Query n r) ≤ T ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    rw [← mul_assoc, ← pow_two, pow_two T]
    exact Nat.mul_le_mul hpair (by omega)
  have hs : r ≤ T := by nlinarith only [hpair]
  have hk : 60000 ≤ T := by omega
  unfold addressCost
  calc
    _ ≤ T + T ^ 2 * (T * T + T * (T + T + T * T * T)) := by gcongr <;> omega
    _ ≤ T ^ 8 := by
      have hv (i : ℕ) (hi : i ≤ 6) : T ^ i ≤ T ^ 6 := Nat.pow_le_pow_right (by omega) hi
      have hb : 6 * T ^ 6 ≤ T ^ 8 := by rw [show T ^ 8 = T ^ 2 * T ^ 6 by ring]; gcongr; nlinarith
      nlinarith only [hv 1 (by decide), hv 4 (by decide), hb]
    _ = _ := by unfold T; rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring

variable [LinearOrder (Name n r)]

theorem addresses_size (hn : 2 ≤ n) (fa : Machine.Ports N l l → Label n r) (i : Fin n)
    (hw : 100000000 ≤ w) (hN : N ≤ 2 ^ w) (hr : 0 < r) (hrN : r ^ (16 * n) ≤ 2 ^ w)
    (hc : 2 ^ n ≤ w) (hI : Fintype.card A.I ≤ w) (he : ∀ z, 512 * A.chargeBits i z ≤ w)
    (hp : Fintype.card (Packet n r d) < (2 ^ w) ^ 8) :
    BNet F (addresses (d := d) A hn fa w i) (2 ^ w * w ^ 48) ∧
      BNet F (A.groupFlags (r := r) (d := d) N i) (2 ^ w * w ^ 48) := by
  have hwN : w < 2 ^ w := Nat.lt_two_pow_self
  have hb : Expansion.registerWidth n r d ≤ w * 8 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact hp
  have hrow : Fintype.card (Class r × A.I) ≤ (2 ^ w) ^ 2 := by
    rw [Fintype.card_prod, show Fintype.card (Class r) = r ^ 3 by simp [Class]; ring, pow_two]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right hr (by omega)).trans hrN) (by omega)
  have hg := A.groupFlags_net (r := r) (d := d) (w := w * 14) (N := N) (M := w / 512) i
    (fun z => by have := he z; omega)
    (hN.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
    (by
      calc
        _ ≤ (2 ^ w) ^ 2 * (2 ^ (w * 8) * 2 ^ w) := by gcongr; omega
        _ = 2 ^ (w * 11) := by rw [pow_mul, pow_mul]; ring
        _ < 2 ^ (w * 14) := Nat.pow_lt_pow_right (by decide) (by omega))
  have hsize := (address_bound A hn hw hr hc hI hb).trans (Nat.mul_le_mul_right _ hrN)
  refine ⟨(addresses_net hg).mono hsize, hg.mono (le_trans ?_ hsize)⟩
  have : Nonempty (Fin (3 * r)) := ⟨⟨0, by omega⟩⟩
  unfold addressCost
  calc
    _ ≤ 0 + 1 * (0 + 1 * (A.flagCost r d (w * 14) + 0 + 0)) := by simp
    _ ≤ _ := by gcongr <;> first | exact Fintype.card_pos | omega

end Unification.OmegaNetworks.Processor
end
