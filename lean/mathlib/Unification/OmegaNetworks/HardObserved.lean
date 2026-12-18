-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardRelay
import Mathlib.Data.Nat.Log

/-! # Checking short bin controls while hiding the unique anchor tape -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows

open Classical Coloring Transcript

variable {H v K m d ℓ u : ℕ} {D Z X : Type}

def anchored (e : Fin H ↪ Anchor v K) (src : Fin H → D → Bool)
    (i : Fin K) (p : BinKey v D) : Bool :=
  p.2.elim (decide ((i, p.1) ∈ Set.range e))
    (fun k => Function.extend e (fun j => src j k) (fun _ => false) (i, p.1))

theorem BinData.anchored {code : (D → Bool) → Descriptor m d ℓ} {l : Inventory H m d}
    (hv : 0 < v) (hs : ∀ i, size (l i) u ≤ v) (hk : bins l u v ≤ K)
    {ix : Index l u} {f : Label H m ℓ} {src : Fin H → D → Bool}
    (hlen : ∀ i, (code (src i)).len = l i) (hf : ∀ i, (code (src i)).label = f i)
    (hi : ∀ i j p (k : Fin (l i j p)), (code (src i)).slot j p k.val = (ix i j ⟨p, k⟩).val) :
    BinData code l u v K hv hs hk ix f src (PackRows.anchored (anchor l u v K hv hs hk) src) :=
  ⟨fun _ _ => decide_eq_true_iff,
    fun i k => (anchor l u v K hv hs hk).injective.extend_apply (fun j => src j k) (fun _ => false) i, hlen, hf, hi⟩

variable [Fintype X] [Fintype D] [Fintype Z] {w j h r cap : ℕ}

/-- The public input determines every anchor bit. Summing over that
intermediate tape therefore preserves the scalar weight. -/
theorem bin_service (F : Type) [Field F] (len : (D → Bool) → ℕ)
    (code : (D → Bool) → Descriptor m d ℓ) (user : (D → Bool) → Fin d → Fin (2 ^ r) → Z → Bool)
    (src : B h → D → X ⊕ Bool) (dst : Fin K → BinOut (2 ^ r) u m ℓ Z → X ⊕ Bool)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hsize : 2 ^ h + K * 2 ^ r ≤ 2 ^ j)
    (hkey : Fintype.card (BinKey (2 ^ r) D) + Fintype.card (BinOut (2 ^ r) u m ℓ Z) < j) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 12 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        let t := anchored (anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk) (fun i => Sum.elim x id ∘ src i)
        f x = if ∀ i, Sum.elim x id ∘ dst i = binFunction u code user (t i) then 1 else 0 := by
  let Y := Fin K × BinKey (2 ^ r) D
  let O := Fin K × BinOut (2 ^ r) u m ℓ Z
  let get (i : Anchor (2 ^ r) K) (k : D) : (X ⊕ Y) ⊕ Bool := .inl (.inr (i.1, i.2, some k))
  let used (i : Anchor (2 ^ r) K) : (X ⊕ Y) ⊕ Bool := .inl (.inr (i.1, i.2, none))
  obtain ⟨t, ht, ht'⟩ := anchor_scatter (m := m) (d := d) (u := u) F len
    (fun i => liftTap ∘ src i) get used hj hj' hc ha hd hsize
  have hK : K ≤ 2 ^ j := (Nat.le_mul_of_pos_right K (Nat.two_pow_pos r)).trans
    ((Nat.le_add_left _ _).trans hsize)
  have hcap : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap := le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj')) (by omega)) ha
  let input (i : Fin K) (k : BinKey (2 ^ r) D) : Y ⊕ Bool := .inl (i, k)
  let tap : Y ⊕ O → (X ⊕ Y) ⊕ Bool := Sum.elim (fun y => .inl (.inr y)) (fun o => liftTap (dst o.1 o.2))
  have hnet := binTransform F code user input (Equiv.refl O) hj hj' hc hcap hkey hK
  obtain ⟨f, hf, hout⟩ := hide_unique hc ht (precompute hc ((tap_depends tap).bnet F) hnet)
  refine ⟨f, ?_, fun x l hs hk hl => ?_⟩
  · have hy : Fintype.card Y + Fintype.card O ≤ 2 ^ j * (2 * w) := by
      rw [show Fintype.card Y = K * Fintype.card (BinKey (2 ^ r) D) by
        rw [Fintype.card_prod, Fintype.card_fin],
        show Fintype.card O = K * Fintype.card (BinOut (2 ^ r) u m ℓ Z) by
          rw [Fintype.card_prod, Fintype.card_fin], ← mul_add]
      exact Nat.mul_le_mul hK (hkey.le.trans (by omega))
    intro a i
    obtain ⟨q, hq, hn⟩ := hf a i
    refine ⟨q, hq.trans ?_, hn⟩
    have hh := Nat.mul_le_mul_left (2 ^ j) (show j ≤ 2 * w by omega)
    simp only [Fintype.card_sum, Install.localCost]
    ring_nf at hy hh ⊢
    omega
  let e := anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  let val := anchored e (fun i => Sum.elim x id ∘ src i)
  let y : Y → Bool := Function.uncurry val
  have unique (z : Y → Bool) : t (Sum.elim x z) = if y = z then 1 else 0 := by
    rw [ht' _ l hs hk (by simpa only [read_lift_fun] using hl)]
    simp only [get, used, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, read_lift]
    congr 1
    apply propext
    constructor
    · rintro ⟨on, data⟩
      funext ⟨i, k, q⟩
      cases q with
      | none => exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (on (i, k)).symm)
      | some j => exact (data (i, k) j).symm
    · rintro rfl
      exact ⟨fun _ => decide_eq_true_iff, fun _ _ => rfl⟩
  rw [hout x y unique]
  simp only [Function.comp_apply]
  congr 1
  apply propext
  simp only [funext_iff, applyRows, tap, input,
    Sum.elim_inl, Sum.elim_inr, Function.comp_def, read_lift]
  exact ⟨fun h i k => (h (i, k)).symm, fun h p => (h p.1 p.2).symm⟩

end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-!
# Joining the two host names to a local header

The physical layout of the identifier is fixed in advance. Each output
bit needs only the activity flag and one bit of the short or long record.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows.Channels
open Classical Coloring Install Transcript

variable {h r n : ℕ}

abbrev Short (r : ℕ) := slots (word (r + 2))
abbrev Long (h : ℕ) := slots (word h) ⊕ slots (word h)

def short : Option (Bool × B r) → Short r → Bool
  | none => fun _ => false
  | some (b, i) => Sum.elim (fun _ => true) (Sum.elim (fun _ => b) ((Format.addr r).code i))

def long (x : B h × B h) : Long h → Bool := (Format.pair (.addr h) (.addr h)).code x

private abbrev Fields (h r : ℕ) := Long h ⊕ slots (word r)

variable (hn : 2 * h + r ≤ n)

private def placeBits : Fields h r ↪ slots (word n) :=
  (Function.Embedding.nonempty_of_card_le (show Fintype.card (Fields h r) ≤ Fintype.card (slots (word n))
    by simpa [Fields, Long, two_mul] using hn)).some

private def takeBit (i : slots (word n)) : Option (Fields h r) :=
  if hit : ∃ j, placeBits hn j = i then some hit.choose else none

private theorem take_place (j : Fields h r) : takeBit hn (placeBits hn j) = some j := by
  have h : ∃ i, placeBits hn i = placeBits hn j := ⟨j, rfl⟩
  rw [takeBit, dite_eq_left h, (placeBits hn).injective h.choose_spec]

private def write (x : Long h → Bool) (y : slots (word r) → Bool) (j : slots (word n)) :=
  (takeBit hn j).elim false (Sum.elim x y)

def code : (B h × B h × B r) ↪ Val (word n) where
  toFun x := (bits (word n)).symm (write hn (long (x.1, x.2.1)) ((Format.addr r).code x.2.2))
  inj' := by
    rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ eq
    have he := (bits (word n)).symm.injective eq
    have hx : (i, j) = (i', j') := by
      apply (Format.pair (.addr h) (.addr h)).code.injective
      funext t
      simpa only [write, take_place, Option.elim_some, Sum.elim_inl, long] using
        congrFun he (placeBits hn (.inl t))
    have hy : k = k' := by
      apply (Format.addr r).code.injective
      funext t
      simpa only [write, take_place, Option.elim_some, Sum.elim_inr] using
        congrFun he (placeBits hn (.inr t))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    rw [hy]

def merge (x : Long h → Bool) (y : Short r → Bool) : Short n → Bool :=
  if y (.inl ()) then Sum.elim (fun _ => true)
    (Sum.elim (fun _ => y (.inr (.inl ()))) (write hn x (fun i => y (.inr (.inr i)))))
  else bits (word (n + 2)) (false, false, Lookup.zero n)

theorem merge_none (x : Long h → Bool) :
    merge hn x (short none) = bits (word (n + 2)) (false, false, Lookup.zero n) := rfl

theorem merge_eq (x : B h × B h) (y : Option (Bool × B r)) :
    merge hn (long x) (short y) = bits (word (n + 2)) (fill (code hn) x y) := by
  cases y with
  | none => rfl
  | some s =>
    obtain ⟨b, k⟩ := s
    funext t
    rcases t with _|_|i
    · rfl
    · rfl
    · exact congrFun ((bits (word n)).apply_symm_apply (write hn (long x) ((Format.addr r).code k))).symm i

private theorem merge_bit (i : Short n) :
    ∃ j : Long h ⊕ Short r, ∀ a b c d, b (.inl ()) = d (.inl ()) →
      Sum.elim a b j = Sum.elim c d j → merge hn a b i = merge hn c d i := by
  rcases i with _ | _ | k
  · refine ⟨.inr (.inl ()), fun a b c d he _ => ?_⟩
    simp only [merge, he, ite_apply, Sum.elim_inl]
  · refine ⟨.inr (.inr (.inl ())), fun a b c d he hf => ?_⟩
    change b _ = d _ at hf
    simp only [merge, he, ite_apply, Sum.elim_inr, Sum.elim_inl, hf]
  · cases hk : takeBit hn k with
    | none =>
      refine ⟨.inr (.inl ()), fun a b c d he _ => ?_⟩
      simp only [merge, he, ite_apply, Sum.elim_inr, write, hk, Option.elim_none]
    | some j =>
      refine ⟨Sum.map id (fun v => .inr (.inr v)) j, fun a b c d he hf => ?_⟩
      simp only [merge, he, ite_apply, Sum.elim_inr, write, hk, Option.elim_some]
      cases j <;> simp_all

variable {F I X : Type} [Field F] [Fintype I] [Fintype X]
    (lg : I → Long h → X ⊕ Bool) (sm : I → Short r → X ⊕ Bool) (out : I → Short n → X ⊕ Bool)

def written (x : X → Bool) : Prop :=
  ∀ i, Sum.elim x id ∘ out i = merge hn (Sum.elim x id ∘ lg i) (Sum.elim x id ∘ sm i)

theorem merge_net : Weight F (fun x => if written hn lg sm out x then 1 else 0)
    (Fintype.card X + 136 * (Fintype.card I * (n + 2)) + 17) := by
  let bad (x : X → Bool) (p : I × Short n) :=
    decide (Sum.elim x id (out p.1 p.2) ≠ merge hn (Sum.elim x id ∘ lg p.1) (Sum.elim x id ∘ sm p.1) p.2)
  have hb : Depends bad 3 := by
    rintro ⟨i, j⟩
    obtain ⟨k, hk⟩ := merge_bit hn j
    obtain ⟨A, ha, h₁⟩ := tap_depends (sm i) (.inl ())
    obtain ⟨B, hb, h₂⟩ := tap_depends (Sum.elim (lg i) (sm i)) k
    obtain ⟨D, hd, h₃⟩ := tap_depends (out i) j
    refine ⟨(A ∪ B) ∪ D, ?_, fun x y he => ?_⟩
    · have := Finset.card_union_le A B
      have := Finset.card_union_le (A ∪ B) D
      omega
    have h₁ := h₁ x y (fun _ h => he _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have h₂ := h₂ x y (fun _ h => he _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have h₃ := h₃ x y (fun _ h => he _ (Finset.mem_union_right _ h))
    have eq : merge hn (Sum.elim x id ∘ lg i) (Sum.elim x id ∘ sm i) j =
        merge hn (Sum.elim y id ∘ lg i) (Sum.elim y id ∘ sm i) j :=
      hk _ _ _ _ h₁ (by cases k <;> exact h₂)
    simp only [Function.comp_apply] at h₃
    simp only [bad, eq, h₃]
  have net := ((hb.bnet F).comp (BNet.any F (I × Short n))).weight
    (Weight.dense F Unit (fun x => if x () then 0 else 1))
  convert net using 1
  · funext x
    have eq : (∃ i, bad x i = true) ↔ ¬written hn lg sm out x := by
      simp only [bad, written, Prod.exists, funext_iff, decide_eq_true_eq, not_forall, Function.comp_apply]
    simp only [Function.comp_apply, decide_eq_true_eq, eq, ite_not]
  · simp only [localCost, Fintype.card_prod, Fintype.card_unit, Short]
    rw [card_slots (word (n + 2)), wd_word]
    omega

end Unification.OmegaNetworks.BatchDescent.PackRows.Channels
end

/-! # Routing and checking normalized internal headers -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows
open Classical Transcript Coloring

variable {X Y D L T P : Type} {h r K d u j w m n cap : ℕ}

def readIndex (r : ℕ) : RelayRead (Fin (2 * 2 ^ r) × Fin (2 * 2 ^ r)) r :=
  fun c i => if he : ∃ j, c (i, j) = true then some he.choose else none

theorem readIndex_eq {c : Fin (2 * 2 ^ r) × Fin (2 * 2 ^ r) → Bool} {i j : Fin (2 * 2 ^ r)}
    (hc : ∀ k, c (i, k) = true ↔ k = j) : readIndex r c i = some j := by
  have he : ∃ k, c (i, k) = true := ⟨j, (hc j).mpr rfl⟩
  rw [readIndex, dite_eq_left he, (hc _).mp he.choose_spec]

theorem delivered_at {Z : Type} (e : B h × Fin d ↪ Address (2 ^ r) K)
    (srcLong : B h × Fin d → Z → X ⊕ Bool) (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (x : X → Bool) (v : Address (2 ^ r) K) (i : B h × Fin d)
    (hb : v.1 = (e i).1) (hr : read (Sum.elim x id ∘ ctrl v.1) v.2 = some (e i).2) :
    delivered e srcLong read ctrl x v = Sum.elim x id ∘ srcLong i := by
  funext t
  rw [delivered, hr, Option.elim_some, hb, Prod.mk.eta, e.injective.extend_apply]
  rfl

private theorem delivered_lift {Z : Type} (e : B h × Fin d ↪ Address (2 ^ r) K)
    (srcLong : B h × Fin d → Z → X ⊕ Bool) (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (x : X → Bool) (y : Y → Bool) (v : Address (2 ^ r) K) :
    delivered e (fun i => liftTap ∘ srcLong i) read (fun i => liftTap ∘ ctrl i) (Sum.elim x y) v =
      delivered e srcLong read ctrl x v := by
  funext k
  simp only [delivered, read_lift_fun, Function.comp_apply, read_lift]

namespace Channels

private theorem cost {X Y T N w : ℕ} (hp : 0 < N) (hy : Y ≤ N * (4 * w)) (ht : T ≤ N * (4 * w)) :
    8 * (X + Y) + 9 * (10 ^ 12 * (X + Y + N * (1 + w)) + 4 * (X + Y + 136 * T + 17)) ≤ 10 ^ 15 * (X + N * (1 + w)) := by
  ring_nf at *
  omega

theorem header_net (F : Type) [Field F] [Fintype X] [Fintype D] [Fintype L] [Fintype T] [Fintype P]
    (len : (D → Bool) → ℕ) (src : B h → D → X ⊕ Bool) (srcLong : B h × Fin d → Long h → X ⊕ Bool)
    (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (sm : Address (2 ^ r) K → Short r → X ⊕ Bool) (out : Address (2 ^ r) K → Short n → X ⊕ Bool)
    (hcode : 2 * h + r ≤ n) (hout : n + 2 ≤ 4 * w) (layout : Long h ↪ T × P)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hL : j + 2 * h + 2 ≤ 4 * w)
    (hsize : 2 ^ h * d + K * (2 * 2 ^ r) ≤ 2 ^ j) (hdpos : 0 < d)
    (hz : Fintype.card L + 2 * ((2 * 2 ^ r) * Fintype.card P) < j) (ht : K * Fintype.card T ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 15 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        f x = if ∀ v, Sum.elim x id ∘ out v =
          merge hcode (delivered (portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk) srcLong read ctrl x v)
            (Sum.elim x id ∘ sm v) then 1 else 0 := by
  let A := Address (2 ^ r) K
  let Y := A × Long h
  let get (a : A) (k : Long h) : (X ⊕ Y) ⊕ Bool := .inl (.inr (a, k))
  have hw : Fintype.card (Long h) = 2 * h := by simp [Long, two_mul]
  obtain ⟨t, ht₁, ht₂⟩ := port_relay (m := m) (u := u) F len (fun i => liftTap ∘ src i)
    (fun i => liftTap ∘ srcLong i) read (fun i => liftTap ∘ ctrl i) get layout hj hj' hc ha hd
    (by rwa [hw]) hsize hdpos hz ht
  have hnet := merge_net (F := F) hcode get (fun i => liftTap ∘ sm i) (fun i => liftTap ∘ out i)
  obtain ⟨f, hf, he⟩ := hide_unique hc ht₁ (of_weight hc hnet)
  refine ⟨f, ?_, fun x l hs hk hl => ?_⟩
  · intro a i
    obtain ⟨v, hv, net⟩ := hf a i
    refine ⟨v, hv.trans ?_, net⟩
    have hi : Fintype.card A ≤ 2 ^ j := by simp only [A, Address, Fintype.card_prod, Fintype.card_fin]; omega
    have hh : Fintype.card Y ≤ 2 ^ j * (4 * w) := by
      rw [show Fintype.card Y = Fintype.card A * Fintype.card (Long h) from Fintype.card_prod .., hw]
      exact Nat.mul_le_mul hi (by omega)
    rw [Fintype.card_sum]
    exact cost (Nat.two_pow_pos j) hh (Nat.mul_le_mul hi hout)
  let e := portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  let values : Y → Bool := Function.uncurry (delivered e srcLong read ctrl x)
  have unique (y : Y → Bool) : t (Sum.elim x y) = if values = y then 1 else 0 := by
    rw [ht₂ _ l hs hk (by simpa only [read_lift_fun] using hl)]
    simp only [delivered_lift]
    congr 1
    exact propext ⟨fun h => funext fun ⟨i, j⟩ => (congrFun (h i) j).symm, by rintro rfl i; rfl⟩
  rw [he x values unique]
  simp only [written, read_lift_fun]
  rfl

end Channels
end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-! # Coordinates of a terminal row layout -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Packing PackRows Coloring Assembly

structure Dimensions where
  /-- Logarithm of the original number of stacks. -/
  h : ℕ
  /-- Number of finest bundles per stack. -/
  b : ℕ
  /-- Number of stacks per row. -/
  q : ℕ
  /-- Half the row capacity in finest bundles. -/
  u : ℕ
  /-- Logarithm of the half-bin capacity in rows. -/
  r : ℕ
  /-- Bits per slice of a finest bundle. -/
  p : ℕ
  /-- Bin count. -/
  K : ℕ
  /-- Number of exterior channels per host. -/
  d : ℕ
  /-- Rows reserved per original exterior name. -/
  n : ℕ
  /-- Bit lengths of a paired internal identifier and an exterior name. -/
  a : ℕ
  e : ℕ
  width : q * b = 2 * u
  cover : n * q = 2 * 2 ^ h
  bpos : 0 < b
  qpos : 0 < q
  ppos : 0 < p

namespace Dimensions
variable (D : Dimensions) {F : Type} (S : Scheme F)

abbrev v := 2 ^ D.r
abbrev z := bundleSize D.v D.p
abbrev Addr := PackRows.Address D.v D.K
abbrev PortCount := 2 * 2 ^ S.d + D.d

abbrev StackBits := Fin D.b × Fin D.z
abbrev Label := Fin D.d × Cell D.h × Fin D.b
abbrev Source := Fin D.u → Option D.Label

abbrev ExteriorBits := Unit ⊕ (Fin D.q × Option (Fin D.h))
abbrev User := Channels.Short D.r ⊕ D.ExteriorBits
abbrev Names := Fin D.e
abbrev BinOutput := BinOut D.v D.u (2 ^ S.h) S.ℓ D.User
abbrev Decisions := (Fin D.K × D.BinOutput S) ⊕ (D.Addr × (Channels.Short D.a ⊕ D.Names))
abbrev Originals (x y : Wire) := (Stack.Outer x y × Cell D.h) × D.StackBits

theorem upos : 0 < D.u := by
  have h := D.width
  have := Nat.mul_pos D.qpos D.bpos
  omega

theorem zpos : 0 < D.z := Nat.mul_pos (by positivity) D.ppos

def cellCode : Cell D.h ↪ (Fin D.h → Bool) :=
  (Fintype.equivOfCardEq (by simp [Cell])).toEmbedding

end Dimensions
end Unification.OmegaNetworks.BatchDescent
end

/-!
# The assignment of endpoint bundles at the terminal stage

Each original stack carries a fixed number of consecutive finest
bundles. Only the local channel and stack key are needed on the
short record. Long exterior names are shared by a host's blocks.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent

open Assembly Coloring PackRows Classical

variable {F : Type} [Field F] {x y : Wire}

abbrev Dimensions.copies (D : Dimensions) := 2 ^ D.h * (D.b * D.z)

structure Assignment (D : Dimensions) (S : Scheme F) (G : Diagram F x y) where
  depth : ℕ
  state : Packing.HostNet F (Stack.fringe (copies x D.copies) (copies y D.copies)) depth D.z
  rows : S.format.obj
  post : S.Posting rows state
  capacity : ℕ
  holders : Stack.Holders G state capacity
  lane : B S.m → Stack.Outer x y → Fin D.d
  separate : ∀ i j a b, holders.core i a = holders.core j b →
    lane (post.host (holders.core i a)) i = lane (post.host (holders.core j b)) j → i = j
  reach : ∀ i, (Finset.univ.image (holders.core i)).card * D.q ≤ 2 ^ D.h
  strips : Strips (Exterior.ports post)

namespace Assignment
variable {D : Dimensions} {S : Scheme F} {G : Diagram F x y} (t : Assignment D S G)

abbrev inner := t.post.channels D.zpos
abbrev loc := t.holders.loc t.post.host t.post.block
abbrev outerCount := Exterior.lengths t.loc t.lane D.b
abbrev inventory := append t.inner.inventory t.outerCount

theorem inject_names (i j a b) (h : (t.loc i a).1 = (t.loc j b).1)
    (e : t.lane (t.loc i a).1 i = t.lane (t.loc j b).1 j) : i = j :=
  t.separate _ _ _ _ (t.post.host.injective h) e

theorem cap (i : Stack.Outer x y) :
    (Finset.univ.image fun s => (t.loc i s).1).card * D.q ≤ Fintype.card (Packing.Cell D.h) := by
  change (Finset.univ.image (t.post.host ∘ t.holders.core i)).card * D.q ≤ _
  rw [← Finset.image_image, Packing.card_cell]
  exact (Nat.mul_le_mul_right _ Finset.card_image_le).trans (t.reach i)

def external := (Exterior.addresses t.post t.holders t.lane D.zpos t.strips).choose

theorem ext_location (j : outer S t.rows D.z) :
    (t.external j).1 = j.val.1 ∧ (t.external j).2.1 = j.val.2.1 :=
  (Exterior.addresses t.post t.holders t.lane D.zpos t.strips).choose_spec.1 j

def pieces : Pieces S t.rows t.inventory D.v D.p :=
  t.post.pieces D.zpos (t.strips.uniform D.zpos) t.external t.ext_location

structure Fits : Prop where
  room : Pieces.Room (l := t.inventory) (u := D.u)
  position : ∀ i, size (t.inventory i) D.u ≤ D.v
  reserve : bins t.inventory D.u D.v ≤ D.K

variable (hw : t.Fits)

abbrev layout := make t.inventory D.u D.v D.K D.upos (by positivity) hw.room hw.position hw.reserve
abbrev index := t.pieces.index hw.room

def endpoint (i : Stack.Outer x y) (s : Packing.Cell D.h) (k : Fin D.b) : Endpoints t.inventory :=
  extendR _ _ (Exterior.point t.loc t.lane D.b ((i, s), k))

def coordinate (q : Endpoints t.inventory) : Fin D.u :=
  t.index hw q.1 q.2.1 q.2.2

def Registered (rows : B S.m → B S.h → D.Source) : Prop :=
  ∀ i j k c s b, rows i j k = some (c, s, b) ↔
    ∃ a : Stack.Outer x y, t.loc a s = (i, j) ∧ t.lane i a = c ∧ t.coordinate hw (t.endpoint a s b) = k

theorem end_bit (i : Stack.Outer x y) (s : Packing.Cell D.h) (k : Fin D.b) (j : Fin D.z) :
    t.pieces.slots (Exterior.ports t.post (((i, s), k), j)).val =
      (t.endpoint i s k, finProdFinEquiv.symm j) := by
  have e := (Exterior.addresses t.post t.holders t.lane D.zpos t.strips).choose_spec.2 ((i, s), k) j
  let u := t.external.symm (Exterior.point t.loc t.lane D.b ((i, s), k))
  change Exterior.ports t.post (((i, s), k), j) = toOuter t.pieces.uniform u j at e
  rw [e]
  unfold toOuter Pieces.slots
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map]
  unfold pieces
  rw [t.post.pieces_outer _ _ _ _ u]
  simp only [u, Equiv.apply_symm_apply, endpoint]

end Assignment
end Unification.OmegaNetworks.BatchDescent
end

/-!
# Canonical row decisions

Short descriptors stay within their bins. Host names and exterior
names follow the selected port anchors. The three parts of the tape
are functional, including every unused bit.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Dimensions
open PackRows Coloring Assembly Classical

variable {F Z X : Type} (D : Dimensions) (S : Scheme F)

abbrev Description (Z : Type) := (Z → Bool) → Descriptor (2 ^ S.h) (D.PortCount S) S.ℓ
abbrev Extras (Z : Type) := (Z → Bool) → Fin D.d → Fin D.v → D.ExteriorBits → Bool
abbrev Group := B S.m × Fin (D.PortCount S)
abbrev Counts := Inventory (2 ^ S.m) (2 ^ S.h) (D.PortCount S)
abbrev CodeFits := 2 * S.m + D.r ≤ D.a

structure FitsControls (Z : Type) [Fintype Z] (w j cap t p : ℕ) : Prop where
  lower : w ≤ j
  upper : j + 1 ≤ 2 * w
  gates : 3 ≤ cap
  large : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap
  desc : Fintype.card Z + (D.r + 1) < j
  short : Fintype.card (BinKey D.v Z) + Fintype.card (D.BinOutput S) < j
  hosts : j + 2 * S.m + 2 ≤ 4 * w
  names : j + D.e + 2 ≤ 4 * w
  slots : 2 ^ S.m * (D.PortCount S) + D.K * (2 * D.v) ≤ 2 ^ j
  code : D.CodeFits S
  head : D.a + 2 ≤ 4 * w
  hosts_fit : 2 * S.m ≤ t * p
  names_fit : D.e ≤ t * p
  slice : (2 * D.v) ^ 2 + 2 * (2 * D.v * p) < j
  slices : D.K * t ≤ 2 ^ j

def exteriorLane (j : Fin (D.PortCount S)) : Option (Fin D.d) :=
  if h : j.val < 2 * 2 ^ S.d then none else
    some ⟨j.val - 2 * 2 ^ S.d, by have := j.isLt; unfold PortCount at this; omega⟩

def flags (code : D.Description S Z) (user : D.Extras Z)
    (x : Z → Bool) (j : Fin (D.PortCount S)) (k : Fin D.v) : D.User → Bool :=
  Sum.elim (Channels.short (Channels.source (2 ^ S.d) D.d D.u D.v (code x).len j k.val))
    (fun z => (D.exteriorLane S j).elim false (fun p => user x p k z))

def longNames (s : S.format.obj) (p : D.Group S) : Channels.Long S.m → Bool :=
  Channels.long (Channels.names (fun i => (s i).1) p.1 p.2)

def extNames (names : B S.m → Fin D.d → D.Names → Bool) (p : D.Group S) : D.Names → Bool :=
  fun j => (D.exteriorLane S p.2).elim false (fun k => names p.1 k j)

def chooseBits {Y : Type} (f : Fin D.K → D.BinOutput S → Y) (i : Fin D.K)
    (p : Fin (2 * D.v) × Fin (2 * D.v)) : Y := f i (.inr (p.1, .inr (.inl p.2)))

def shortBits {Y : Type} (f : Fin D.K → D.BinOutput S → Y) (r : D.Addr)
    (j : Channels.Short D.r) : Y := f r.1 (.inr (r.2, .inr (.inr (.inl j))))

def fetch {Y : Type} (anc : D.Group S ↪ D.Addr) (b : Fin D.K → D.BinOutput S → Bool)
    (labels : D.Group S → Y → Bool) (i : D.Addr) (k : Y) : Bool :=
  (readIndex D.r (D.chooseBits S b i.1) i.2).elim false fun j =>
    Function.extend anc (fun a => labels a k) (fun _ => false) (i.1, j)

def decideRows (hn : D.CodeFits S) (code : D.Description S Z) (user : D.Extras Z)
    (sd : B S.m → Z → Bool) (r : S.format.obj) (ext : B S.m → Fin D.d → D.Names → Bool)
    (l : D.Counts S) (hs : ∀ i, size (l i) D.u ≤ D.v) (hk : bins l D.u D.v ≤ D.K) :
    D.Decisions S → Bool :=
  let a := anchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk
  let b g := binFunction D.u code (D.flags S code user) (anchored a sd g)
  let e := portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk
  Sum.elim (Function.uncurry b) fun i =>
    Sum.elim (Channels.merge hn (D.fetch S e b (D.longNames S r) i.1) (D.shortBits S b i.1))
      (D.fetch S e b (D.extNames S ext) i.1) i.2

end Unification.OmegaNetworks.BatchDescent.Dimensions
end

/-! # Checking the terminal decisions from short and long descriptors -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Dimensions
open PackRows Coloring Assembly Classical Transcript

variable {F Z X : Type} (D : Dimensions) (S : Scheme F)

private def hostTap (ts : S.format.pins → X ⊕ Bool) (a : D.Group S) : Channels.Long S.m → X ⊕ Bool :=
  let own := Sum.inr ∘ (Format.addr S.m).code a.1
  if h : a.2.val < 2 * 2 ^ S.d then
    let k := Channels.decodeLane ⟨a.2.val, h⟩
    let other j := ts (a.1, .inl (k.2, j))
    if k.1 then Sum.elim other own else Sum.elim own other
  else Sum.elim own own

private theorem hostTap_eq (ts : S.format.pins → X ⊕ Bool) (x : X → Bool) :
    (fun a => Sum.elim x id ∘ D.hostTap S ts a) =
      D.longNames S (S.format.code.symm (Sum.elim x id ∘ ts)) := by
  let r := S.format.code.symm (Sum.elim x id ∘ ts)
  have he (i : B S.m) (j : B S.d) (t : slots (word S.m)) :
      Sum.elim x id (ts (i, .inl (j, t))) = (Format.addr S.m).code ((r i).1 j) t :=
    (congrFun (S.format.code.apply_symm_apply (Sum.elim x id ∘ ts)) (i, .inl (j, t))).symm
  funext a t
  unfold hostTap longNames Channels.names
  by_cases h : a.2.val < 2 * 2 ^ S.d
  · simp only [dite_eq_left h]
    cases (Channels.decodeLane ⟨a.2.val, h⟩).1 <;> cases t <;> first | rfl | exact he _ _ _
  · simp only [dite_eq_right h]
    cases t <;> rfl

private def extTap (ext : B S.m → Fin D.d → D.Names → X ⊕ Bool) (p : D.Group S)
    (j : D.Names) : X ⊕ Bool :=
  (D.exteriorLane S p.2).elim (.inr false) (fun k => ext p.1 k j)

private theorem extTap_eq (ext : B S.m → Fin D.d → D.Names → X ⊕ Bool) (x : X → Bool) :
    (fun p => Sum.elim x id ∘ D.extTap S ext p) = D.extNames S (fun i j => Sum.elim x id ∘ ext i j) := by
  funext p k
  unfold extTap extNames
  simp only [Function.comp_apply]
  cases D.exteriorLane S p.2 <;> rfl

private theorem fetch_eq {Y : Type} (e : D.Group S ↪ D.Addr)
    (b : Fin D.K → D.BinOutput S → X ⊕ Bool) (src : D.Group S → Y → X ⊕ Bool) (x : X → Bool) :
    delivered e src (readIndex D.r) (D.chooseBits S b) x =
      D.fetch S e (fun i => Sum.elim x id ∘ b i) (fun p => Sum.elim x id ∘ src p) := rfl

private theorem tape_ok {A B C Y Z : Type} (b : A → B → Bool)
    (l : (A → B → Bool) → C → Y → Bool) (r : (A → B → Bool) → C → Z → Bool)
    (x : (A × B) ⊕ (C × (Y ⊕ Z)) → Bool) :
    let p i j := x (.inl (i, j))
    (∀ i, p i = b i) ∧ (∀ i, (fun j => x (.inr (i, .inl j))) = l p i) ∧
      (∀ i, (fun j => x (.inr (i, .inr j))) = r p i) ↔
        x = Sum.elim (Function.uncurry b) (fun i => Sum.elim (l b i.1) (r b i.1) i.2) := by
  intro p
  constructor
  · rintro ⟨a, h, k⟩
    rw [funext a] at h k
    funext i
    rcases i with ⟨i, j⟩ | ⟨i, j|j⟩
    · exact congrFun (a i) j
    · exact congrFun (h i) j
    · exact congrFun (k i) j
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable [Field F] [Fintype X] [Fintype Z] {w j cap t p : ℕ} (h : D.FitsControls S Z w j cap t p)
    (ts : S.format.pins → X ⊕ Bool) (ext : B S.m → Fin D.d → D.Names → X ⊕ Bool)
    (sd : B S.m → Z → X ⊕ Bool) (dst : D.Decisions S → X ⊕ Bool)
    (code : D.Description S Z) (user : D.Extras Z)

theorem controls_net :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 16 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : D.Counts S) (hs : ∀ i, size (l i) D.u ≤ D.v) (hk : bins l D.u D.v ≤ D.K),
        (∀ i, (code (Sum.elim x id ∘ sd i)).len = l i) →
        f x = if Sum.elim x id ∘ dst = D.decideRows S h.code code user (fun i => Sum.elim x id ∘ sd i)
          (S.format.code.symm (Sum.elim x id ∘ ts)) (fun i j => Sum.elim x id ∘ ext i j) l hs hk
          then 1 else 0 := by
  let len x := size (code x).len D.u
  let b i j := dst (.inl (i, j))
  let head i j := dst (.inr (i, .inl j))
  let name i j := dst (.inr (i, .inr j))
  let read := readIndex D.r
  let ctrl := D.chooseBits S b
  have hp : 0 < D.PortCount S := by unfold PortCount; positivity
  have hsize : 2 ^ S.m + D.K * D.v ≤ 2 ^ j :=
    (Nat.add_le_add (Nat.le_mul_of_pos_right _ hp) (Nat.mul_le_mul_left _ (by omega))).trans h.slots
  have hsli : Fintype.card (Fin (2 * D.v) × Fin (2 * D.v)) + 2 * ((2 * D.v) * Fintype.card (Fin p)) < j := by
    simpa [pow_two] using h.slice
  have ht : D.K * Fintype.card (Fin t) ≤ 2 ^ j := by simpa using h.slices
  obtain ⟨a, ha, ea⟩ := bin_service F len code (D.flags S code user) sd b h.lower h.upper h.gates h.large
    h.desc hsize h.short
  obtain ⟨e₁⟩ : Nonempty (Channels.Long S.m ↪ Fin t × Fin p) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Channels.Long, two_mul] using h.hosts_fit)
  obtain ⟨g, hg, eg⟩ := Channels.header_net (m := 2 ^ S.h) (u := D.u) F len sd (D.hostTap S ts)
    read ctrl (D.shortBits S b) head h.code h.head e₁ h.lower h.upper h.gates h.large
    h.desc h.hosts h.slots hp hsli ht
  obtain ⟨e₂⟩ : Nonempty (D.Names ↪ Fin t × Fin p) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Names] using h.names_fit)
  obtain ⟨k, hk, ek⟩ := port_relay (m := 2 ^ S.h) (u := D.u) F len sd (D.extTap S ext)
    read ctrl name e₂ h.lower h.upper h.gates h.large h.desc (by simpa [Names] using h.names)
    h.slots hp hsli ht
  have net := wide_mul h.gates ha (wide_mul h.gates hg hk)
  refine ⟨fun x => a x * (g x * k x), ?_, fun x l hs hr he => ?_⟩
  · intro a i
    obtain ⟨s, hv, hv'⟩ := net a i
    exact ⟨s, hv.trans (by omega), hv'⟩
  have hl (i) : len (Sum.elim x id ∘ sd i) = counts l D.u i := by unfold len counts; rw [he]
  change a x * (g x * k x) = _
  rw [ea _ l hs hr hl, eg _ l hs hr hl, ek _ l hs hr hl]
  simp only [read, ctrl, D.fetch_eq, D.hostTap_eq, D.extTap_eq, ite_mul, one_mul, zero_mul, ← ite_and]
  let e := portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hr
  let left y i := Channels.merge h.code
    (D.fetch S e y (D.longNames S (S.format.code.symm (Sum.elim x id ∘ ts))) i) (D.shortBits S y i)
  let right y := D.fetch S e y (D.extNames S (fun i j => Sum.elim x id ∘ ext i j))
  congr 1
  exact propext (tape_ok _ left right (Sum.elim x id ∘ dst))

end Unification.OmegaNetworks.BatchDescent.Dimensions
end

/-! # Reading the controls at an allocated port row -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows

variable {Z A : Type} {H u K m d ℓ r : ℕ} {code : (Z → Bool) → Descriptor m d ℓ}
    {l : Inventory H m d} {hs : ∀ i, size (l i) u ≤ 2 ^ r} {hk : bins l u (2 ^ r) ≤ K}
    {ix : Index l u} {f : Label H m ℓ} {src : Fin H → Z → Bool}
    {inp : Fin K → BinKey (2 ^ r) Z → Bool} (b : BinData code l u (2 ^ r) K (Nat.two_pow_pos _) hs hk ix f src inp)
    (flags : (Z → Bool) → Fin d → Fin (2 ^ r) → A → Bool)
    (hu : 0 < u) (ha : ∀ i j, arity (l i) j ≤ u)

local notation "arr" => make l u (2 ^ r) K hu (Nat.two_pow_pos r) ha hs hk
local notation "anc" => portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk

include b in
theorem BinData.user_at (p : PortRows l u) (a : A) :
    let i := (arr).portLoc p
    binFunction u code flags (inp i.1) (.inr (i.2, .inr (.inr a))) =
      flags (src p.1) p.2.1 (p.2.2.castLE (ports_le hs ..)) a := by
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [b.user flags hu ha]
  constructor
  · rintro ⟨p', h, k, hk', hw⟩
    have := (arr).portLoc.injective h
    subst p'
    rw [show k = p.2.2.castLE (ports_le hs ..) from Fin.ext hk'] at hw
    exact hw
  · exact fun hh => ⟨p, rfl, _, rfl, hh⟩

include b in
theorem BinData.user_off (i : Address (2 ^ r) K) (hi : i ∉ Set.range (arr).portLoc) (a : A) :
    binFunction u code flags (inp i.1) (.inr (i.2, .inr (.inr a))) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p, hp, _⟩ := (b.user flags hu ha i a).mp h
  exact hi ⟨p, hp⟩

include b in
theorem BinData.read_port (p : PortRows l u) :
    let i := (arr).portLoc p
    readIndex r (fun y => binFunction u code flags (inp i.1) (.inr (y.1, .inr (.inl y.2)))) i.2 =
      some ((anc) (p.1, p.2.1)).2 := by
  intro i
  refine readIndex_eq (fun k => ?_)
  rw [b.choose flags hu ha]
  exact ⟨fun ⟨q, hq, eq⟩ => (arr).portLoc.injective hq ▸ eq, fun h => ⟨p, rfl, h⟩⟩

include b in
theorem BinData.read_off (i : Address (2 ^ r) K) (hi : i ∉ Set.range (arr).portLoc) :
    readIndex r (fun y => binFunction u code flags (inp i.1) (.inr (y.1, .inr (.inl y.2)))) i.2 = none := by
  apply dite_eq_right
  rintro ⟨j, hj⟩
  obtain ⟨p, hp, _⟩ := (b.choose flags hu ha i j).mp hj
  exact hi ⟨p, hp⟩

end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-! # Interpreting the decisions for a registered placement -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Assembly PackRows Coloring Classical

namespace Dimensions

variable {F Z Y : Type} {D : Dimensions} {S : Scheme F}
    {l : D.Counts S} {hs : ∀ i, size (l i) D.u ≤ D.v} {hk : bins l D.u D.v ≤ D.K}
    {code : D.Description S Z} {ix : Index l D.u} {f : PackRows.Label (2 ^ S.m) (2 ^ S.h) S.ℓ}
    {sd : B S.m → Z → Bool} {inp : Fin D.K → BinKey D.v Z → Bool}
    (data : BinData code l D.u D.v D.K (Nat.two_pow_pos _) hs hk ix f sd inp)
    (user : D.Extras Z) (ha : ∀ i j, arity (l i) j ≤ D.u)

local notation "out" => (fun g => binFunction D.u code (D.flags S code user) (inp g))
local notation "arr" => make l D.u D.v D.K D.upos (Nat.two_pow_pos _) ha hs hk
local notation "anc" => portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk

include data in
private theorem fetch_at (y : D.Group S → Y → Bool) (p : PortRows l D.u) :
    D.fetch S anc out y ((arr).portLoc p) = y (p.1, p.2.1) := by
  let i := (arr).portLoc p
  have hb : i.1 = ((anc) (p.1, p.2.1)).1 := rfl
  have hr : readIndex D.r (D.chooseBits S out i.1) i.2 = some ((anc) (p.1, p.2.1)).2 :=
    data.read_port (D.flags S code user) D.upos ha p
  funext k
  change D.fetch S anc out y i k = _
  rw [fetch, hr, Option.elim_some, hb, Prod.mk.eta, (anc).injective.extend_apply]

include data in
private theorem fetch_off (y : D.Group S → Y → Bool) (i : D.Addr) (h : i ∉ Set.range (arr).portLoc) :
    D.fetch S anc out y i = fun _ => false := by
  have hr : readIndex D.r (D.chooseBits S out i.1) i.2 = none :=
    data.read_off (D.flags S code user) D.upos ha i h
  funext k
  rw [fetch, hr, Option.elim_none]

end Dimensions

namespace Assignment

variable {F Z : Type} [Field F] {x y : Wire} {S : Scheme F} {D : Dimensions} {G : Diagram F x y}
    (t : Assignment D S G) (hw : t.Fits) (hc : D.CodeFits S) (user : D.Extras Z) (sd : B S.m → Z → Bool)
    (ext : B S.m → Fin D.d → D.Names → Bool)

structure Observed (v : D.Decisions S → Bool) : Prop where
  moves : ∀ i b, v (.inl (i, .inl b)) = (t.layout hw).moves i b
  format : ∀ i b, v (.inl (i.1, .inr (i.2, .inl b))) = (t.layout hw).format (t.index hw) (labels S t.rows) i b
  head : ∀ i b, v (.inr (i, .inl b)) =
    OmegaNetworks.bits (word (D.a + 2)) (t.inner.header (t.layout hw) hw.position (Channels.code hc) i) b
  flags : ∀ (a : PortRows t.inventory D.u) b, let i := (t.layout hw).portLoc a
    v (.inl (i.1, .inr (i.2, .inr (.inr (.inr b))))) =
      (D.exteriorLane S a.2.1).elim false
        (fun k => user (sd a.1) k (a.2.2.castLE (ports_le hw.position ..)) b)
  name : ∀ (a : PortRows t.inventory D.u) b,
    v (.inr ((t.layout hw).portLoc a, .inr b)) = D.extNames S ext (a.1, a.2.1) b
  flags_off : ∀ i ∉ Set.range (t.layout hw).portLoc, ∀ b,
    v (.inl (i.1, .inr (i.2, .inr (.inr (.inr b))))) = false
  name_off : ∀ i ∉ Set.range (t.layout hw).portLoc, ∀ b, v (.inr (i, .inr b)) = false

theorem observed (code : D.Description S Z)
    (hlen : ∀ i, (code (sd i)).len = t.inventory i)
    (hlabel : ∀ i, (code (sd i)).label = labels S t.rows i)
    (hslot : ∀ i j p (k : Fin (t.inventory i j p)),
      (code (sd i)).slot j p k.val = (t.index hw i j ⟨p, k⟩).val) :
    t.Observed hw hc user sd ext
      (D.decideRows S hc code user sd t.rows ext t.inventory hw.position hw.reserve) := by
  let flags := D.flags S code user
  let a := anchor t.inventory D.u D.v D.K (Nat.two_pow_pos _) hw.position hw.reserve
  let e := portAnchor t.inventory D.u D.v D.K (Nat.two_pow_pos _) hw.position hw.reserve
  let b (g) := binFunction D.u code flags (anchored a sd g)
  let L := t.layout hw
  have data := BinData.anchored (Nat.two_pow_pos _) hw.position hw.reserve hlen hlabel hslot
  have atPort (p : PortRows t.inventory D.u) (j : D.User) :
      b (L.portLoc p).1 (.inr ((L.portLoc p).2, .inr (.inr j))) =
        flags (sd p.1) p.2.1 (p.2.2.castLE (ports_le hw.position ..)) j :=
    data.user_at flags D.upos hw.room p j
  have offPort (i : D.Addr) (h : i ∉ Set.range L.portLoc) (j : D.User) :
      b i.1 (.inr (i.2, .inr (.inr j))) = false := data.user_off flags D.upos hw.room i h j
  refine ⟨data.moves flags D.upos hw.room, data.format flags D.upos hw.room,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    change Channels.merge hc (D.fetch S e b (D.longNames S t.rows) i) (D.shortBits S b i) k =
      OmegaNetworks.bits (word (D.a + 2)) (t.inner.header L hw.position (Channels.code hc) i) k
    by_cases hi : i ∈ Set.range L.portLoc
    · obtain ⟨p, rfl⟩ := hi
      have hlong : D.fetch S e b (D.longNames S t.rows) (L.portLoc p) =
          Channels.long (Channels.names (fun i => (t.rows i).1) p.1 p.2.1) :=
        Dimensions.fetch_at data user hw.room _ p
      have hshort : D.shortBits S b (L.portLoc p) = Channels.short
          (Channels.source (2 ^ S.d) D.d D.u D.v (t.inventory p.1) p.2.1 p.2.2.val) := by
        funext j
        have he := atPort p (.inl j)
        simpa only [Dimensions.shortBits, flags, Dimensions.flags, Sum.elim_inl, hlen, Fin.val_castLE] using he
      rw [hlong, hshort, Channels.merge_eq]
      obtain ⟨i, j, r⟩ := p
      rw [t.post.header_eq_fill D.zpos L hw.position (Channels.code hc) D.upos]
    · have hshort : D.shortBits S b i = Channels.short none := funext fun j => offPort i hi (.inl j)
      rw [hshort, Channels.merge_none, t.inner.header_absent L hw.position (Channels.code hc) i hi]
  · exact fun p j => atPort p (.inr j)
  · exact fun p j => congrFun (Dimensions.fetch_at data user hw.room (D.extNames S ext) p) j
  · exact fun i hi j => offPort i hi (.inr j)
  · exact fun i hi j => congrFun (Dimensions.fetch_off data user hw.room (D.extNames S ext) i hi) j

end Assignment
end Unification.OmegaNetworks.BatchDescent
end

/-!
# Summing the port tape

Use an independent service to check the original exterior positions.
The zero pad outside the image of the pin embedding ensures that every
setting of the free interior wires contributes once.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows
open Assembly Coloring Transcript Classical

variable {F X : Type} [Field F] {S : Scheme F} {r : S.format.obj}
    {u v K p d a : ℕ} {l : Inventory (2 ^ S.m) (2 ^ S.h) d}

namespace Wires
variable (T : Wires S u v K p a (X ⊕ Tape u v K p))

def correctPacket (A : Pieces S r l v p) (L : PackRows.Layout l u v K)
    (π : PacketPlan (Address v K) a) : Prop :=
  ∀ y : Tape u v K p → Bool, Links.pad (A.inside L) y →
    ((∀ i, (π.head i).1 = true → Function.curry y (π.peer i) = Function.curry y i) ↔
      ∀ i j, S.Joins r i j → y (A.inside L i) = y (A.inside L j))

def correctExterior (A : Pieces S r l v p) (L : PackRows.Layout l u v K) (z : S.exposed r → Bool)
    (g : (X ⊕ Tape u v K p → Bool) → F) (x : X → Bool) : Prop :=
  ∀ y, Links.pad (A.inside L) y →
    g (Sum.elim x y) = if ∀ i, y (A.inside L i.val) = z i then 1 else 0

local instance : DecidableEq (Tape u v K p) := Classical.decEq _

omit [Field F] in
private theorem condition (p q : Prop) [Decidable p] [Decidable q] {d : Decidable (p ∧ q)} (a b : F) :
    @ite F (p ∧ q) d a b = if p then if q then a else b else b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem sum_tape (x : X → Bool) (A : Pieces S r l v p) (L : PackRows.Layout l u v K)
    (π : PacketPlan (Address v K) a) (z : S.exposed r → Bool)
    (g : (X ⊕ Tape u v K p → Bool) → F)
    (hr : ∀ y, T.read (Sum.elim x y) = y)
    (hp : correctPacket A L π) (he : correctExterior A L z g x) :
    (∑ y, T.test A L π (Sum.elim x y) * g (Sum.elim x y)) = S.eval r z := by
  let e := A.inside L
  have hi : Function.Injective (Links.put e) := by
    intro a b eq
    rw [← Links.read_put e a, eq, Links.read_put]
  symm
  unfold Scheme.eval
  refine Fintype.sum_of_injective (Links.put e) hi _ _ ?_ ?_
  · intro y hy
    have hn : ¬ Links.pad e y := fun h => hy ⟨_, Links.put_read _ h⟩
    simp [test, hr, hn, e]
  · intro y
    have h := Links.padded e y
    have hy := Links.read_put e y
    have hj (i) : Links.put e y (e i) = y i := congrFun hy i
    unfold test
    rw [hr, he _ h]
    simp only [hp _ h, hj, Scheme.Agrees, ← Function.comp_assoc, show A.inside L = e from rfl,
      h, true_and, hy, mul_ite, mul_one, mul_zero]
    exact condition (∀ i : S.exposed r, y i.val = z i) (∀ i j, S.Joins r i j → y i = y j) _ _

theorem evaluator [Fintype X] {w j cap m : ℕ} {U : Set (Table F)}
    (ok : Fits S u v K p a w j cap) (hU : SortTables F w ⊆ U)
    (g : (X ⊕ Tape u v K p → Bool) → F) (hg : WideWeight F cap U g m) :
    ∃ f : (X → Bool) → F, WideWeight F cap U f
        (10000000 * (Fintype.card X + 2 ^ j * (1 + w) + m)) ∧
      ∀ (r : S.format.obj) (d : ℕ) (l : Inventory (2 ^ S.m) (2 ^ S.h) d)
        (A : Pieces S r l v p) (ha : Pieces.Room (l := l) (u := u))
        (L : PackRows.Layout l u v K) (π : PacketPlan (Address v K) a)
        (z : S.exposed r → Bool) (x : X → Bool),
        (∀ y, T.Supplied A ha L π.head (Sum.elim x y)) → (∀ y, T.read (Sum.elim x y) = y) →
        correctPacket A L π → correctExterior A L z g x → f x = S.eval r z := by
  obtain ⟨f, hf, he⟩ := T.service ok
  let Y := Tape u v K p
  let cost := 500000 * (Fintype.card (X ⊕ Y) + 2 ^ j * (1 + w))
  let job (b : Bool) := if b then f else g
  let charge (b : Bool) := if b then cost else m
  have H (b : Bool) : WideWeight F cap U (job b) (charge b) := by
    cases b
    · exact hg
    · intro v i
      obtain ⟨k, hk, h⟩ := hf v i
      exact ⟨k, hk, h.mono le_rfl hU⟩
  have net := wide_sum job (fun _ => id) charge ok.gates H
  have hY : Fintype.card Y ≤ 2 ^ j * w := by
    simp only [Y, Fintype.card_prod, Fintype.card_fin]
    apply Nat.mul_le_mul ok.slots
    have := ok.move
    have := ok.upper
    change 2 * u * bundleSize v p ≤ w
    omega
  refine ⟨fun x => ∑ y : Y → Bool, f (Sum.elim x y) * g (Sum.elim x y), ?_, ?_⟩
  · intro v i
    obtain ⟨k, hk, hn⟩ := net v i
    refine ⟨k, ?_, ?_⟩
    · simp only [Fintype.sum_bool, charge, Bool.false_eq_true, ite_true, ite_false, cost,
        Fintype.card_sum] at hk
      have small : Fintype.card Y ≤ 2 ^ j * (1 + w) := hY.trans (Nat.mul_le_mul_left _ (by omega))
      dsimp only [Y] at small hk; omega
    · simpa [weightedSum, job] using hn
  · intro r d l A ha L π z x hs hr hp hg
    trans ∑ y, T.test A L π (Sum.elim x y) * g (Sum.elim x y)
    · exact Finset.sum_congr rfl (fun y _ => congrArg (· * _) (he _ _ _ _ _ _ _ _ (hs y)))
    · exact T.sum_tape x A L π z g hr hp hg

end Wires
end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-!
# Computing exterior controls from one host's short labels

Each block lists only channel, stack number and segment. Count distinct
stacks, order them by the fixed stack index, and take prefixes across
blocks. Global exterior names do not enter this computation.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Exterior
open Packing Finset
open scoped Classical

variable (D : Dimensions) {J : Type} {H k : ℕ}

def listed (l : D.Source) (c : Fin D.d) :=
  univ.filter fun s : Cell D.h => ∃ i t, l i = some (c, s, t)

def countAt (l : D.Source) (c : Fin D.d) := (listed D l c).card * D.b

def prior (l : D.Source) (c : Fin D.d) (s : Cell D.h) :=
  ((listed D l c).filter fun t => Fintype.equivFin (Cell D.h) t < Fintype.equivFin _ s).card

def ordinal (l : Fin k → D.Source) (c : Fin D.d) (t : Fin k) (s : Cell D.h) :=
  PackRows.start (fun x => (listed D (l x) c).card) t + prior D (l t) c s

def occupied (l : Fin k → D.Source) (c : Fin D.d) (r : Fin D.v) (i : Fin D.q) (s : Cell D.h) : Prop :=
  ∃ t, s ∈ listed D (l t) c ∧
    ordinal D l c t s / D.q = r.val ∧ ordinal D l c t s % D.q = i.val

def readAddr (l : Fin k → D.Source) (c : Fin D.d) (r : Fin D.v) (i : Fin D.q) : Option (Cell D.h) :=
  if h : ∃ s, occupied D l c r i s then some h.choose else none

def program (rows : Fin k → D.Source) (channel : Fin D.d) (ord : Fin D.v) : D.ExteriorBits → Bool
  | .inl _ => decide (∃ i s, occupied D rows channel ord i s)
  | .inr (i, j) => encode ((readAddr D rows channel ord i).map D.cellCode) j

variable (loc : J → Cell D.h → Fin H × Fin k) (χ : Fin H → J → Fin D.d)
  (rows : Fin H → Fin k → D.Source)

def Accurate : Prop := ∀ i j c s, s ∈ listed D (rows i j) c ↔ ∃ t, loc t s = (i, j) ∧ χ i t = c

def Separate : Prop :=
  ∀ i j a b, (loc i a).1 = (loc j b).1 → χ (loc i a).1 i = χ (loc j b).1 j → i = j

namespace Accurate
variable {D loc χ rows} (a : Accurate D loc χ rows) (sep : Separate D loc χ)
include a sep

theorem listed_eq (i : J) (s : Cell D.h) (t : Fin k) :
    let v := (loc i s).1
    listed D (rows v t) (χ v i) = univ.filter (fun j => loc i j = (v, t)) := by
  intro v
  ext j
  rw [a, mem_filter_univ]
  refine ⟨?_, fun h => ⟨i, h, rfl⟩⟩
  rintro ⟨l, hl, hc⟩
  have hv : (loc l j).1 = (loc i s).1 := by rw [hl]
  have e := sep l i j s hv (by rwa [hv])
  subst l; exact hl

theorem prior_eq (i : J) (s : Cell D.h) :
    prior D (rows (loc i s).1 (loc i s).2) (χ (loc i s).1 i) s =
      (univ.filter fun t => loc i t = loc i s ∧
        Fintype.equivFin (Cell D.h) t < Fintype.equivFin _ s).card := by
  rw [prior, a.listed_eq sep i s, filter_filter]

variable [Fintype J]

theorem counts_eq (v : Fin H) (t : Fin k) (c : Fin D.d) :
    counts loc χ v t c = (listed D (rows v t) c).card := by
  have hf := lengths_eq loc χ 1 v t c
  simp only [lengths, mul_one] at hf
  rw [hf]
  apply card_bij (fun x _ => x.2)
  · intro x hx
    obtain ⟨hl, hc⟩ := (mem_filter.mp hx).2
    exact (a _ _ _ _).mpr ⟨x.1, hl, by simpa only [hl] using hc⟩
  · intro x hx y hy he
    obtain ⟨hl, hc⟩ := (mem_filter.mp hx).2
    obtain ⟨hl', hc'⟩ := (mem_filter.mp hy).2
    exact Prod.ext (sep _ _ _ _ (congrArg Prod.fst (hl.trans hl'.symm)) (hc.trans hc'.symm)) he
  · intro i hi
    obtain ⟨j, hj, hc⟩ := (a _ _ _ _).mp hi
    exact ⟨(j, i), mem_filter.mpr ⟨mem_univ _, hj, by simpa only [hj] using hc⟩, rfl⟩

theorem countAt (v : Fin H) (t : Fin k) (c : Fin D.d) :
    Exterior.countAt D (rows v t) c = lengths loc χ D.b v t c := by
  rw [lengths, Exterior.countAt, a.counts_eq sep]

theorem point_slot (i : J) (s : Cell D.h) (q : Fin D.b) :
    (point loc χ D.b ((i, s), q)).2.2.2.val =
      prior D (rows (loc i s).1 (loc i s).2) (χ (loc i s).1 i) s * D.b + q.val := by
  rw [Exterior.point_slot, stack_slot loc χ sep, a.prior_eq sep]

theorem rank (i : J) (s : Cell D.h) : PackRows.rank _ (stack loc χ (i, s)) =
    ordinal D (rows (loc i s).1) (χ (loc i s).1 i) (loc i s).2 s := by
  unfold PackRows.rank ordinal
  rw [stack_slot loc χ sep, a.prior_eq sep]
  congr 2
  funext t
  exact a.counts_eq sep _ _ _

end Accurate
end Unification.OmegaNetworks.BatchDescent.Exterior
end

/-! # Reading the exterior stacks of a registered assignment -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Assignment
open Packing Coloring PackRows Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F} {G : Diagram F x y}
  (t : Assignment D S G) (hw : t.Fits)

theorem accurate {rows : B S.m → B S.h → D.Source} (h : t.Registered hw rows) :
    Exterior.Accurate D t.loc t.lane rows := by
  intro i j c s
  simp only [Exterior.listed, Finset.mem_filter_univ]
  constructor
  · rintro ⟨k, b, hh⟩
    obtain ⟨a, h₁, h₂, _⟩ := (h _ _ _ _ _ _).mp hh
    exact ⟨a, h₁, h₂⟩
  · rintro ⟨a, h₁, h₂⟩
    let b : Fin D.b := ⟨0, D.bpos⟩
    exact ⟨t.coordinate hw (t.endpoint a s b), b, (h _ _ _ _ _ _).mpr ⟨a, h₁, h₂, rfl⟩⟩

def descriptor : Exterior.Descriptor (Stack.Outer x y) (Cell D.h) D.Addr (Fin D.q) D.n :=
  (Exterior.make_descriptor t.loc t.lane t.inject_names D.bpos D.qpos t.cap
    (by simpa using D.cover) D.width _ (t.layout hw)).choose

theorem placement (i : Stack.Outer x y) (s : Cell D.h) (k : Fin D.b) :
    let slot := (t.layout hw).portSlots (t.endpoint i s k)
    slot.1 = ((t.descriptor hw).place (i, s)).1 ∧
      slot.2.val = ((t.descriptor hw).place (i, s)).2.val * D.b + k.val :=
  (Exterior.make_descriptor t.loc t.lane t.inject_names D.bpos D.qpos t.cap
    (by simpa using D.cover) D.width _ (t.layout hw)).choose_spec i s k

end Unification.OmegaNetworks.BatchDescent.Assignment
end

/-! # Correct exterior fields at every occupied port -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Assignment
open Packing Coloring PackRows Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F} {G : Diagram F x y}
  (t : Assignment D S G) (hw : t.Fits)

private theorem portrow_iff {H m d u : ℕ} {l : Inventory H m d} (s : Endpoints l) (r : PortRows l u) :
    portRow l u s = r ↔ s.1 = r.1 ∧ s.2.2.1 = r.2.1 ∧ rank l s / (2 * u) = r.2.2.val := by
  constructor
  · intro h; subst r; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨v, c, k⟩ := r
    rintro ⟨rfl, rfl, he⟩
    exact congrArg (fun z => (⟨s.1, s.2.2.1, z⟩ : PortRows l u)) (Fin.ext he)

/-- Identify a stack at an inside address by its host, channel, and
ordinal in the concatenation of the blocks of that channel. -/
theorem placed_iff (r : PortRows t.inventory D.u) (q : Fin D.q) (i : Stack.Outer x y) (s : Cell D.h) :
    let n := rank _ (Exterior.stack t.loc t.lane (i, s))
    (t.descriptor hw).place (i, s) = ((t.layout hw).portLoc r, q) ↔
      (t.loc i s).1 = r.1 ∧ Fin.natAdd (2 * 2 ^ S.d) (t.lane (t.loc i s).1 i) = r.2.1 ∧
        n / D.q = r.2.2.val ∧ n % D.q = q.val := by
  intro n
  let j : Fin D.b := ⟨0, D.bpos⟩
  have h := t.placement hw i s j
  have eq : rank t.inventory (t.endpoint i s j) = n * D.b := by
    unfold endpoint inventory outerCount
    rw [rank_extendR, Exterior.point_rank]; rfl
  have col : ((t.descriptor hw).place (i, s)).2.val = n % D.q := by
    have hh := h.2
    rw [(t.layout hw).ordinal, eq, ← D.width, Nat.mul_mod_mul_right] at hh
    exact Nat.mul_right_cancel D.bpos hh.symm
  rw [Prod.ext_iff, ← h.1, (t.layout hw).locate, (t.layout hw).portLoc.injective.eq_iff,
    portrow_iff, eq, ← D.width, Nat.mul_div_mul_right _ _ D.bpos]
  simp only [Fin.ext_iff, col, and_assoc]
  rfl

variable {rows : B S.m → B S.h → D.Source} (ok : t.Registered hw rows)
  (r : PortRows t.inventory D.u) (c : Fin D.d) (o : Fin D.v)
  (hc : r.2.1 = Fin.natAdd (2 * 2 ^ S.d) c) (hr : r.2.2.val = o.val)
include ok hc hr

theorem occupied_iff (q : Fin D.q) (s : Cell D.h) :
    Exterior.occupied D (rows r.1) c o q s ↔
      ∃ i, (t.descriptor hw).place (i, s) = ((t.layout hw).portLoc r, q) := by
  have ac := t.accurate hw ok
  constructor
  · rintro ⟨j, hj, h₁, h₂⟩
    obtain ⟨i, hi, he⟩ := (ac _ _ _ _).mp hj
    refine ⟨i, (t.placed_iff hw r q i s).mpr ?_⟩
    simp only [ac.rank t.inject_names, hi, he, hc, hr, h₁, h₂, and_self]
  · rintro ⟨i, h⟩
    obtain ⟨hi, he, h₁, h₂⟩ := (t.placed_iff hw r q i s).mp h
    rw [hc, Fin.natAdd_inj, hi] at he
    rw [ac.rank t.inject_names, hi, he] at h₁ h₂
    exact ⟨(t.loc i s).2, (ac _ _ _ _).mpr ⟨i, Prod.ext hi rfl, he⟩, h₁.trans hr, h₂⟩

theorem program_active :
    Exterior.program D (rows r.1) c o (.inl ()) = ((t.descriptor hw).owner ((t.layout hw).portLoc r)).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [Exterior.program, decide_eq_true_eq, Option.isSome_iff_exists]
  constructor
  · rintro ⟨q, s, h⟩
    obtain ⟨i, hi⟩ := (t.occupied_iff hw ok r c o hc hr q s).mp h
    exact ⟨i, ((t.descriptor hw).addr_eq _ _ _ _).mpr hi |>.1⟩
  · rintro ⟨i, hi⟩
    obtain ⟨s, hs⟩ := ((t.descriptor hw).owner_eq _ _).mp hi
    exact ⟨_, s, (t.occupied_iff hw ok r c o hc hr _ s).mpr ⟨i, Prod.ext hs rfl⟩⟩

theorem program_addr (q : Fin D.q) {i : Stack.Outer x y}
    (hi : (t.descriptor hw).owner ((t.layout hw).portLoc r) = some i) :
    (fun j => Exterior.program D (rows r.1) c o (.inr (q, j))) =
      Exterior.encode (((t.descriptor hw).addr ((t.layout hw).portLoc r) q).map D.cellCode) := by
  have eq s : Exterior.occupied D (rows r.1) c o q s ↔
      (t.descriptor hw).addr ((t.layout hw).portLoc r) q = some s := by
    rw [t.occupied_iff hw ok r c o hc hr]
    simp only [← (t.descriptor hw).addr_eq, hi, Option.some.injEq, exists_eq_left']
  have he : Exterior.readAddr D (rows r.1) c o q =
      (t.descriptor hw).addr ((t.layout hw).portLoc r) q := by
    unfold Exterior.readAddr
    split
    · rename_i h
      exact ((eq _).mp h.choose_spec).symm
    · rename_i h
      cases hx : (t.descriptor hw).addr _ q with
      | none => rfl
      | some s => exact (h ⟨s, (eq s).mpr hx⟩).elim
  simp only [Exterior.program, he]

end Unification.OmegaNetworks.BatchDescent.Assignment
end

/-!
# Fixed taps for the two terminal checks

A complete row groups stacks for the exterior test. The same offsets
are read as finest bundles for the table and internal-wire tests.
No payload bits are identified when forming the arrays.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Assembly Coloring PackRows Classical

variable {F X : Type} {x y : Wire} {S : Scheme F} {D : Dimensions}

abbrev Dimensions.Tape (D : Dimensions) := PackRows.Tape D.u D.v D.K D.p

def Dimensions.userBit (D : Dimensions) (S : Scheme F) (i : D.Addr) (k : D.ExteriorBits) :
    D.Decisions S := .inl (i.1, .inr (i.2, .inr (.inr (.inr k))))

def Dimensions.offset (D : Dimensions) (j : Fin D.q) (p : D.StackBits) : Body D.u D.v D.p :=
  ((finProdFinEquiv (j, p.1)).cast D.width, finProdFinEquiv.symm p.2)

structure Screen (D : Dimensions) (S : Scheme F) (x y : Wire) (X : Type) where
  source : D.Originals x y → X
  tape : D.Decisions S → X
  names : Stack.Outer x y ↪ (D.Names → Bool)

namespace Screen
variable (Q : Screen D S x y X)

def int : Wires S D.u D.v D.K D.p D.a (X ⊕ D.Tape) where
  control i k := .inl (.inl (Q.tape (.inl (i, .inl k))))
  format i k := .inl (.inl (Q.tape (.inl (i.1, .inr (i.2, .inl k)))))
  head i k := .inl (.inl (Q.tape (.inr (i, .inl k))))
  body i := .inl (.inr i)

def ext : Exterior.Input (X ⊕ D.Tape) D.Addr (Stack.Outer x y) (Packing.Cell D.h)
    (Fin D.q) D.Names (Fin D.h) D.StackBits where
  names := Q.names
  keys := D.cellCode
  header i
    | none => .inl (.inl (Q.tape (D.userBit S i (.inl ()))))
    | some k => .inl (.inl (Q.tape (.inr (i, .inr k))))
  body i
    | (j, .inl k) => .inl (.inl (Q.tape (D.userBit S i (.inr (j, k)))))
    | (j, .inr p) => .inl (.inr (i, D.offset j p))
  source i s k := .inl (Q.source ((i, s), k))

variable [Field F] {G : Diagram F x y} (t : Assignment D S G) (hw : t.Fits)

def Flags (hn : 2 * S.m + D.r ≤ D.a) (z : X → Bool) : Prop :=
  let L := t.layout hw
  let c := z ∘ Q.tape
  (∀ i b, c (.inl (i, .inl b)) = L.moves i b) ∧
  (∀ i b, c (.inl (i.1, .inr (i.2, .inl b))) = L.format (t.index hw) (labels S t.rows) i b) ∧
  (∀ i b, c (.inr (i, .inl b)) =
    bits (word (D.a + 2)) (t.inner.header L hw.position (Channels.code hn) i) b) ∧
  (∀ i, Exterior.flag (c (D.userBit S i (.inl ()))) (fun b => c (.inr (i, .inr b))) =
    ((t.descriptor hw).owner i).map Q.names) ∧
  ∀ i j, (t.descriptor hw).owner i = some j → ∀ k,
    Exterior.decode (fun b => c (D.userBit S i (.inr (k, b)))) =
      ((t.descriptor hw).addr i k).map D.cellCode

def supplied (z : X → Bool) (i : S.exposed t.rows) : Bool :=
  let a := (Exterior.ports t.post).symm i
  z (Q.source (a.1.1, a.1.2, a.2))

theorem supplied_at (z : X → Bool) (i : Stack.Outer x y) (s : Packing.Cell D.h)
    (j : Fin D.b) (k : Fin D.z) :
    Q.supplied t z (Exterior.ports t.post (((i, s), j), k)) = z (Q.source ((i, s), j, k)) := by
  simp [supplied]

theorem inside_at (i : Stack.Outer x y) (s : Packing.Cell D.h) (j : Fin D.b) (k : Fin D.z) :
    t.pieces.inside (t.layout hw) (Exterior.ports t.post (((i, s), j), k)).val =
      (((t.descriptor hw).place (i, s)).1, D.offset ((t.descriptor hw).place (i, s)).2 (j, k)) := by
  unfold Pieces.inside
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, t.end_bit]
  obtain ⟨ha, hb⟩ := t.placement hw i s j
  refine Prod.ext ha (Prod.ext (Fin.ext ?_) rfl)
  change _ = j.val + D.b * ((t.descriptor hw).place (i, s)).2.val
  exact hb.trans (by ring)

theorem correct_ext (z : X → Bool) (v : D.Tape → Bool) :
    Q.ext.Supplied (Sum.elim z v) (t.descriptor hw).owner (t.descriptor hw).addr ↔
      ∀ i, v (t.pieces.inside (t.layout hw) i.val) = Q.supplied t z i := by
  rw [Exterior.Descriptor.supplied]
  constructor
  · intro h i
    obtain ⟨⟨⟨⟨j, s⟩, u⟩, k⟩, rfl⟩ := (Exterior.ports t.post).surjective i
    rw [inside_at, Q.supplied_at]
    exact h j s (u, k)
  · rintro h j s ⟨u, k⟩
    specialize h (Exterior.ports t.post (((j, s), u), k))
    rw [inside_at, Q.supplied_at] at h
    exact h

end Screen
end Unification.OmegaNetworks.BatchDescent
end

section
/-! # Capacity bounds for checking the exterior and interior arrays -/

namespace Unification.OmegaNetworks.BatchDescent.Dimensions
open PackRows

variable {F : Type} (D : Dimensions) (S : Assembly.Scheme F)

/-- A stack has one activity bit, its address and its payload. -/
abbrev recordWidth := D.h + 1 + D.b * D.z

structure FitsScreen (x y : Wire) (w j cap : ℕ) : Prop where
  core : Wires.Fits S D.u D.v D.K D.p D.a w j cap
  code : 2 * S.m + D.r ≤ D.a
  wide : w ≤ D.e + D.q * D.recordWidth + 2
  narrow : D.e + D.q * D.recordWidth + 2 ≤ 4 * w
  small : 2 * (D.q * D.recordWidth + 1) < j
  slots : D.K * (2 * D.v) + (wd x + wd y) * D.n ≤ 2 ^ j
  arity : 2 * 2 ^ (D.h + 2) * (D.recordWidth + 1) ≤ min cap (min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)))

variable {D S} {x y : Wire} {w j cap : ℕ}

theorem FitsScreen.tape (f : D.FitsScreen S x y w j cap) :
    Fintype.card D.Tape ≤ 2 ^ j * w := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  apply Nat.mul_le_mul f.core.slots
  change 2 * D.u * D.z ≤ w
  have hm := f.core.move
  have := f.core.upper
  change (4 * D.v * D.u) ^ 2 + 2 * (2 * D.u * D.z) < j at hm
  omega

theorem FitsScreen.supply (f : D.FitsScreen S x y w j cap) :
    (wd x + wd y) * 2 ^ (D.h + 2) * (D.h + D.b * D.z + 3) ≤ 6 * 2 ^ j * w := by
  have h := f.small
  have := f.core.upper
  have hw : D.q * D.recordWidth ≤ w := by omega
  have hr : D.h + D.b * D.z + 3 ≤ 3 * D.recordWidth := by unfold recordWidth; omega
  have hs : (wd x + wd y) * D.n ≤ 2 ^ j := (Nat.le_add_left ..).trans f.slots
  calc
    _ ≤ (wd x + wd y) * 2 ^ (D.h + 2) * (3 * D.recordWidth) := Nat.mul_le_mul_left _ hr
    _ = 6 * ((wd x + wd y) * D.n) * (D.q * D.recordWidth) := by
      rw [show 2 ^ (D.h + 2) = 2 * (D.n * D.q) by rw [D.cover, pow_add]; ring]
      ring
    _ ≤ 6 * 2 ^ j * w := Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hw

end Unification.OmegaNetworks.BatchDescent.Dimensions
end

/-!
# A single terminal evaluator for all supported layouts

The same weighted network receives original data and all row decisions.
Its scalar value is the ordered-span contraction named by the decisions.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Screen
open Assembly PackRows Transcript Classical

variable {F X : Type} [Field F] {x y : Wire} {S : Scheme F} {D : Dimensions}
    (Q : Screen D S x y X) {w j cap : ℕ}

private theorem valid {G : Diagram F x y} (t : Assignment D S G) (hw : t.Fits)
    (hn : 2 * S.m + D.r ≤ D.a) (x : X → Bool) (hx : Q.Flags t hw hn x) (y : D.Tape → Bool) :
    Q.ext.Valid D.n (Sum.elim x y) (t.descriptor hw).owner (t.descriptor hw).addr :=
  (t.descriptor hw).valid _ _ hx.2.2.2.1 hx.2.2.2.2

variable [Fintype X]

private theorem exterior (h : D.FitsScreen S x y w j cap) :
    ∃ g : (X ⊕ D.Tape → Bool) → F,
      WideWeight F cap (Allowed F w) g (10000000 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (G : Diagram F x y) (t : Assignment D S G) (hw : t.Fits) b,
        Q.Flags t hw h.code b →
        Wires.correctExterior t.pieces (t.layout hw) (Q.supplied t b) g b := by
  have hc : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap := by
    apply le_trans _ h.core.large
    have := h.core.upper
    gcongr; omega
  have hcard : Fintype.card (Exterior.Body (Fin D.q) (Fin D.h) D.StackBits) = D.q * D.recordWidth := by
    simp [Dimensions.recordWidth]
  have hsrc : Fintype.card (Stack.Outer x y) = wd x + wd y := by simp
  have room : Fintype.card (Packing.Cell D.h) + D.n * Fintype.card (Fin D.q) ≤ 2 ^ (D.h + 2) := by
    rw [Packing.card_cell, Fintype.card_fin, D.cover, pow_add]
    omega
  obtain ⟨g, hg, he⟩ := Q.ext.supply (F := F) h.core.gates h.core.lower h.core.upper hc
    (by rw [hcard, Fintype.card_fin]; exact h.wide)
    (by rw [hcard, Fintype.card_fin]; exact h.narrow)
    (by rw [hcard]; exact h.small)
    (by rw [hsrc, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact h.slots) room
    (by
      simp only [Fintype.card_fin, Fintype.card_prod]
      have hr := h.arity
      rw [show D.recordWidth + 1 = D.h + D.b * D.z + 2 by unfold Dimensions.recordWidth; omega] at hr
      exact hr)
  refine ⟨g, ?_, fun G t hw b hb y _ => ?_⟩
  · intro a i
    obtain ⟨v, hv, hnet⟩ := hg a i
    refine ⟨v, ?_, hnet⟩
    rw [hsrc, Fintype.card_sum, Fintype.card_fin,
      show Fintype.card D.StackBits = D.b * D.z by simp] at hv
    have ht := h.tape
    have hS := h.supply
    rw [mul_assoc 6] at hS
    have := Nat.mul_le_mul_left (2 ^ j) (Nat.le_add_left w 1)
    omega
  · rw [he _ _ _ (Q.valid t hw h.code b hb y), Q.correct_ext]
    split <;> rfl

theorem run (h : D.FitsScreen S x y w j cap) :
    ∃ g : (X → Bool) → F, WideWeight F cap (Allowed F w) g
        (10 ^ 15 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (G : Diagram F x y) (t : Assignment D S G) (hw : t.Fits) b,
        Q.Flags t hw h.code b → g b = S.eval t.rows (Q.supplied t b) := by
  obtain ⟨f, hf, ef⟩ := Q.exterior h
  obtain ⟨g, hg, eg⟩ := Q.int.evaluator h.core sort_allowed f hf
  refine ⟨g, ?_, fun G t hw b hb => ?_⟩
  · intro a i
    obtain ⟨v, hv, hnet⟩ := hg a i
    exact ⟨v, by omega, hnet⟩
  · obtain ⟨π, hπ, hlinks⟩ := t.post.core_plan D.zpos (t.strips.uniform D.zpos) t.external
      t.ext_location (t.layout hw) hw.position (Channels.code h.code)
    apply eg _ _ _ t.pieces hw.room (t.layout hw) π (Q.supplied t b) b _
      (fun _ => rfl) hlinks (ef _ _ _ _ hb)
    intro y
    rw [hπ]
    exact ⟨fun i => funext (hb.1 i), fun i => funext (hb.2.1 i),
      fun i => funext fun k => (hb.2.2.1 i k).symm⟩

end Unification.OmegaNetworks.BatchDescent.Screen
end

/-!
# Decoding the weight of a contracted station

Atom arguments refer either to exposed arguments of the new station
or to wires summed out inside it. Neither the decoder nor the atom
values need the absolute names of any exterior or internal wires.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Classical

structure History (F X : Type) where
  A : Type
  E : Type
  [atoms : Fintype A]
  [internal : Fintype E]
  I : A → Type
  value : ∀ a, (I a → Bool) → F
  read : ∀ a, I a → X ⊕ E

attribute [instance] History.atoms History.internal

namespace History
variable {F X V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}

def eval (H : History F X) (x : X → Bool) :=
  ∑ z : H.E → Bool, ∏ t, H.value t (Sum.elim x z ∘ H.read t)

variable {G : Diagram F a b} (C : G.Clustering V E)

/-- Track a port all the way through a cluster. Both ends of a hidden
wire give the very same address. -/
def address : G.End → C.collapse.End ⊕ (Σ v, C.hidden v)
  | .inl (.inl x) => .inl (.inl (.inl x))
  | .inr (.inl y) => .inl (.inr (.inl y))
  | .inl (.inr e) => (C.edges.symm e).map (fun i => .inl (.inr i)) id
  | .inr (.inr e) => (C.edges.symm e).map (fun i => .inr (.inr i)) id

def named (G : Diagram F a b) (v : G.V) : G.Port v ↪ G.End where
  toFun i := G.portEquiv ⟨v, i⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj_iff.mp (G.portEquiv.injective h)).2

omit [Field F] in
private theorem sample (G : Diagram F a b) (v : G.V) (x y) :
    Transcript.sample (G.table v) (Sum.elim x y ∘ named G v) = G.weight v x y := rfl

private theorem read_address (w : C.collapse.End → Bool) (z : C.Inside) (p : G.End) :
    Sum.elim w (fun e => z e.1 e.2) (address C p) =
      Sum.elim (C.lift (w ∘ Sum.inl) z) (C.lift (w ∘ Sum.inr) z) p := by
  rcases p with (i|e)|(j|e)
  · rfl
  · change Sum.elim _ _ ((C.edges.symm e).map _ _) = Sum.elim _ _ (C.edges.symm e)
    cases C.edges.symm e <;> rfl
  · rfl
  · change Sum.elim _ _ ((C.edges.symm e).map _ _) = Sum.elim _ _ (C.edges.symm e)
    cases C.edges.symm e <;> rfl

variable (H : History F X) (v : V) (out : C.collapse.Port v ≃ X)

/-- A certificate checked pointwise on the atom and bit names. -/
structure Presents where
  atom : H.A ≃ {t // C.owner t = v}
  hidden : H.E ≃ C.hidden v
  arg : ∀ i, G.Port (atom i).val → H.I i
  localValue : ∀ i w, H.value i w = Transcript.sample (G.table (atom i).val) (w ∘ arg i)
  links : ∀ i j, address C (named G (atom i).val j) =
    (H.read i (arg i j)).map (fun p => named C.collapse v (out.symm p)) (fun e => ⟨v, hidden e⟩)

abbrev Bit := C.collapse.End ⊕ (Σ u, C.hidden u)

def embed (hidden : H.E ≃ C.hidden v) : X ⊕ H.E → Bit C :=
  Sum.map (fun p => named C.collapse v (out.symm p)) (fun e => ⟨v, hidden e⟩)

def factor (t : G.V) (w : Bit C → Bool) : F :=
  G.weight t (w ∘ address C ∘ Sum.inl) (w ∘ address C ∘ Sum.inr)

/-- A local correspondence may omit idle factors. Its tests need no
choice of an ordering of the old atom arguments. -/
structure Traces where
  atom : H.A ↪ {t // C.owner t = v}
  hidden : H.E ≃ C.hidden v
  entry : ∀ i w, H.value i (w ∘ embed C H v out hidden ∘ H.read i) = factor C (atom i) w
  idle : ∀ t ∉ Set.range atom, ∀ w, factor C t.val w = 1

variable {C H v out}

def Presents.traces (p : Presents C H v out) : Traces C H v out where
  atom := p.atom.toEmbedding
  hidden := p.hidden
  idle j hj := (hj (p.atom.surjective j)).elim
  entry i w := by
    rw [p.localValue, factor, ← sample]
    apply congrArg
    funext t
    change w (embed C H v out p.hidden (H.read i (p.arg i t))) = _
    unfold embed
    rw [← p.links]
    simp only [Function.comp_apply]
    cases named G (p.atom i).val t <;> rfl

theorem Traces.correct (p : Traces C H v out) (x : X → Bool) :
    H.eval x = Transcript.sample (C.collapse.table v) (x ∘ out) := by
  let f := named C.collapse v
  let w := Function.extend f (x ∘ out) (fun _ => false)
  have hw (t : C.collapse.Port v) : w (named C.collapse v t) = x (out t) :=
    f.injective.extend_apply _ _ _
  have eqn : x ∘ out = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) ∘ f := by
    funext t; rw [Function.comp_apply, ← hw]
    change w (f t) = Sum.elim _ _ (f t)
    cases f t <;> rfl
  rw [eqn, sample, C.weight_collapse]
  unfold eval
  refine Fintype.sum_equiv (p.hidden.arrowCongr (Equiv.refl Bool)) _ _ ?_
  intro z
  let Z : C.Inside := Function.update (fun _ _ => false) v (z ∘ p.hidden.symm)
  let tape : Bit C → Bool := Sum.elim w (fun e => Z e.1 e.2)
  have hread : Sum.elim x z = tape ∘ embed C H v out p.hidden := by
    funext t
    cases t with
    | inl t => simp [tape, embed, hw]
    | inr e => simp [tape, embed, Z]
  have ha : tape ∘ address C = Sum.elim (C.lift (w ∘ Sum.inl) Z) (C.lift (w ∘ Sum.inr) Z) :=
    funext (read_address C w Z)
  have hf (i : G.V) :
      G.weight i (C.lift (w ∘ Sum.inl) Z) (C.lift (w ∘ Sum.inr) Z) = factor C i tape := by
    unfold factor
    simp only [← Function.comp_assoc, ha]
    rfl
  change _ = ∏ t : {t // C.owner t = v}, G.weight t (C.lift _ Z) (C.lift _ Z)
  simp only [hf, hread, Function.comp_assoc, p.entry]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image p.atom))]
  · rw [Finset.prod_image p.atom.injective.injOn]
  · intro j _ hj
    exact p.idle j (by simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using hj) tape

theorem Presents.correct (p : Presents C H v out) (x : X → Bool) :
    H.eval x = Transcript.sample (C.collapse.table v) (x ∘ out) :=
  p.traces.correct x

end History
end Unification.OmegaNetworks.Assembly
end

/-!
# Local contraction codes

A port reference describes an entire contiguous fragment. The bit
width of a bundle may exceed the size of the code. A common length
table can, for example, give lengths and offsets in bundle units.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History
open Coloring Classical

abbrev Positions {e : ℕ} (w : B e → ℕ) := Σ i, Fin (w i)

/-- The dictionary and the length scale are fixed across all sites. -/
structure Menu (F : Type) (l s d : ℕ) where
  width : B l → B s → ℕ
  value : (i : B l) → (Positions (width i) → Bool) → F
  length : B d → ℕ

/-- The flag is set for a hidden span. -/
abbrev pointer (e d : ℕ) : Format := .pair .bit (.pair (.addr e) (.addr d))

abbrev code (m e l s d : ℕ) : Format :=
  .pair (.vec e (.addr d)) (.vec m (.pair .bit (.pair (.addr l) (.vec s (pointer e d)))))

theorem width_code (m e l s d : ℕ) :
    (code m e l s d).width = 2 ^ e * d + 2 ^ m * (1 + (l + 2 ^ s * (1 + (e + d)))) := by
  simp [code, pointer]

namespace Menu
variable {F : Type} {m e l s d : ℕ} (M : Menu F l s d)
variable (w : B e → ℕ) (c : (code m e l s d).obj)

abbrev Atom := {i : B m // (c.2 i).1 = true}
abbrev label (i : Atom c) := (c.2 i).2.1
abbrev ref (i : Atom c) (j : B s) := (c.2 i).2.2 j
abbrev hidden (j : B e) := M.length (c.1 j)

def capacity (p : (pointer e d).obj) :=
  if p.1 then M.hidden c p.2.1 else w p.2.1

def Fits : Prop :=
  ∀ (i : Atom c) (j : B s) (t : Fin (M.width (label c i) j)),
    M.length (ref c i j).2.2 + t.val < M.capacity w c (ref c i j)

def resolve (p : (pointer e d).obj) (t : Fin (M.capacity w c p)) :
    Positions w ⊕ Positions (M.hidden c) :=
  if h : p.1 then .inr ⟨p.2.1, ⟨t.val, by simpa [capacity, h] using t.isLt⟩⟩
  else .inl ⟨p.2.1, ⟨t.val, by simpa [capacity, h] using t.isLt⟩⟩

def history (h : M.Fits w c) : History F (Positions w) where
  A := Atom c
  E := Positions (M.hidden c)
  I i := Positions (M.width (label c i))
  value i := M.value (label c i)
  read i p := M.resolve w c (ref c i p.1) ⟨_, h i p.1 p.2⟩

/-- A table is decoded without access to its global station number. -/
def decode [Field F] (x : Positions w → Bool) : F :=
  if h : M.Fits w c then (M.history w c h).eval x else 0

theorem decode_eq [Field F] {V E : Type} [Fintype V] [Fintype E] {a b : Wire}
    {G : Diagram F a b} (C : G.Clustering V E) (v : V)
    (p : C.collapse.Port v ≃ Positions w) (h : M.Fits w c)
    (trace : Traces C (M.history w c h) v p) (x : Positions w → Bool) :
    M.decode w c x = Transcript.sample (C.collapse.table v) (x ∘ p) := by
  rw [decode, dite_eq_left h]
  exact trace.correct x

end Menu
end Unification.OmegaNetworks.Assembly.History
end

/-!
# Packing local histories at their actual widths

Every tag is a nonnegative integer. Its length is the number of bits
needed to represent it, with zero using no bits. Store a short length
at every slot and enumerate the truncated tags in the corresponding
product space. The long part of the new tag is bounded by the *sum*
of the occupied lengths, with coefficient one.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Dense
open Coloring
open scoped Classical

def used (n : ℕ) := Nat.clog 2 (n + 1)

theorem used_le {n d : ℕ} : used n ≤ d ↔ n < 2 ^ d := by
  exact Nat.clog_le_iff_le_pow (by decide)

@[simp] theorem used_zero : used 0 = 0 := by simp [used]

variable {I : Type} [Fintype I] [DecidableEq I] {l k : ℕ}

def cost (x : I → B l) := ∑ i, used (x i).val

def widths (x : I → B l) (i : I) : B (used l) :=
  ⟨used (x i).val, (used_le.mpr (x i).isLt).trans_lt (used_le.mp le_rfl)⟩

abbrev values (b : I → B (used l)) := (i : I) → B (b i).val

def trim (x : I → B l) : values (widths x) :=
  fun i => ⟨(x i).val, used_le.mp le_rfl⟩

def header (I : Type) [Fintype I] (k l : ℕ) := k + Fintype.card I * used l

private def heads : B k × (I → B (used l)) ≃ B (header I k l) :=
  Fintype.equivOfCardEq (by simp [B, ← pow_mul, mul_comm]; rw [header, pow_add])

private def number {b : I → B (used l)} (v : values b) : ℕ :=
  (Fintype.equivFin (values b) v).val

def pack (z : B k × (I → B l)) : ℕ :=
  (heads (z.1, widths z.2)).val + 2 ^ (header I k l) * number (trim z.2)

theorem length (z : B k × (I → B l)) : used (pack z) ≤ header I k l + cost z.2 := by
  have hn : number (trim z.2) < 2 ^ cost z.2 := by
    have h := (Fintype.equivFin (values (widths z.2)) (trim z.2)).isLt
    change number (trim z.2) < Fintype.card (values (widths z.2)) at h
    change number (trim z.2) < Fintype.card ((i : I) → B ((widths z.2) i).val) at h
    rw [Fintype.card_pi] at h
    simp only [B, Fintype.card_fin, Finset.prod_pow_eq_pow_sum] at h
    exact h
  rw [used_le, pow_add]
  unfold pack
  calc
    _ < 2 ^ (header I k l) + 2 ^ (header I k l) * number (trim z.2) :=
      Nat.add_lt_add_right (heads (z.1, widths z.2)).isLt _
    _ = 2 ^ (header I k l) * (number (trim z.2) + 1) := by rw [mul_add, mul_one, add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hn

private theorem number_eq {a b : I → B (used l)} {v : values a} {w : values b}
    (h : a = b) (e : number v = number w) : ∀ i, (v i).val = (w i).val := by
  subst b
  have hh : v = w := (Fintype.equivFin _).injective (Fin.ext e)
  simp only [hh, implies_true]

theorem injective : Function.Injective (pack (I := I) (k := k) (l := l)) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  have he := congrArg (· % 2 ^ (header I k l)) h
  simp only [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)] at he
  have hh := heads.injective (Fin.ext he)
  obtain ⟨rfl, hw⟩ := Prod.mk.inj hh
  have he' : number (trim x) = number (trim y) := by
    unfold pack at h
    rw [he] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h)
  have hxy : x = y := funext fun i => Fin.ext (number_eq hw he' i)
  rw [hxy]

end Unification.OmegaNetworks.Assembly.History.Dense
end

/-!
# Interpreting the local stub arrays

A colony label is unique only inside its host. A neighbor index is
local to the source host. Neither field needs global address bits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Match
open Coloring Packing

variable {V E P : Type} {r d h e k ℓ : ℕ}

/-- Common indexing of all local arrays. Source and destination use
the same convention for colony labels. -/
structure Stubs (src dst : E → P) (ix : E → Cell r) (owner : P → V) (d h e ℓ : ℕ) where
  block : Cell r ↪ B h
  tag : P → B ℓ
  separate : ∀ p q, owner p = owner q → tag p = tag q → p = q
  stub : E → B e
  unique : ∀ i j, src i = src j → ix i = ix j → stub i = stub j → i = j
  near : E → B d
  neighbor : ∀ i j, src i = src j → (near i = near j ↔ owner (dst i) = owner (dst j))

namespace Stubs
variable {src dst : E → P} {ix : E → Cell r} {owner : P → V}
  (f : Stubs src dst ix owner d h e ℓ)

def pos (i : E) := (rowIndex h e).symm (f.block (ix i), f.stub i)
def key (p : P) := (Labels h ℓ d).serial (0, f.tag p, 0)

variable (x : V → (Input d h e k ℓ).obj) (c : Color r)

/-- The active records enumerate exactly the outgoing units. Only the
local and remote colony keys on those units must be correct. -/
structure Records : Prop where
  active : ∀ v b j, (((x v).2.1 b).2 j).1 = true ↔
    ∃ i, owner (src i) = v ∧ f.block (ix i) = b ∧ f.stub i = j
  color : ∀ i, (x (owner (src i))).1 (f.block (ix i)) = true ↔ thick c (ix i)
  label : ∀ i, ((x (owner (src i))).2.1 (f.block (ix i))).1 = f.tag (src i)
  slot : ∀ i, (((x (owner (src i))).2.1 (f.block (ix i))).2 (f.stub i)).2.1 = f.near i
  remote : ∀ i, (x (owner (src i))).2.2 (f.block (ix i)) (f.near i) = f.tag (dst i)

theorem represents (rec : f.Records x c) (p : P) :
    (rows (x (owner p))).Represents src dst ix c p f.pos (f.key p) := by
  have addr (i : E) : rowIndex h e (f.pos i) = (f.block (ix i), f.stub i) :=
    (rowIndex h e).apply_symm_apply _
  have source (i : E) : (rows (x (owner (src i)))).src (f.pos i) = f.key (src i) := by
    simp only [Rows.src, rows, addr, rec.label, key]
  have dest (i : E) : (rows (x (owner (src i)))).dest (f.pos i) =
      (Labels h ℓ d).serial (0, f.tag (dst i), f.near i) := by
    simp only [Rows.dest, rows, addr, rec.slot, rec.remote]
  constructor
  · intro i j hi hj eq
    have hr := congrArg (rowIndex h e) eq
    rw [addr, addr] at hr
    exact f.unique i j (hi.trans hj.symm) (f.block.injective (Prod.mk.inj hr).1) (Prod.mk.inj hr).2
  · intro i hi
    simp only [Rows.active, rows, addr]
    exact (rec.active _ _ _).mpr ⟨i, congrArg owner hi, rfl, rfl⟩
  · intro j hj ht
    obtain ⟨i, ho, hb, hs⟩ := (rec.active (owner p) _ _).mp hj
    have hp : f.pos i = j := (rowIndex h e).injective ((addr i).trans (Prod.ext hb hs))
    rw [← ho, ← hp, source] at ht
    have he := (Labels h ℓ d).serial.injective ht
    exact ⟨i, f.separate _ _ ho (congrArg (fun z => z.2.1) he), hp⟩
  · intro i hi
    simpa only [hi] using source i
  · intro i hi
    subst p
    simpa only [Rows.thick, rows, addr] using rec.color i
  · intro i j hi hj
    have ht := dest i
    have hu := dest j
    rw [hi] at ht
    rw [hj] at hu
    rw [ht, hu, Equiv.apply_eq_iff_eq]
    have hn := f.neighbor i j (hi.trans hj.symm)
    constructor
    · intro eq
      exact f.separate _ _ (hn.mp (congrArg (fun z => z.2.2) eq)) (congrArg (fun z => z.2.1) eq)
    · intro eq
      rw [eq, hn.mpr (congrArg owner eq)]
  · intro i j _ _
    simp only [Rows.item, rows, addr, Equiv.apply_eq_iff_eq, Prod.mk.injEq, and_true,
      f.block.injective.eq_iff]

end Stubs
end Unification.OmegaNetworks.Assembly.Match
end
