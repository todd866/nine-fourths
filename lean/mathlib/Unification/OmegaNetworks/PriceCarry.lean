-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceMerge

open Unification.OmegaNetworks.Compression.Rounds

/-!
A map on border spans that respects the named bits and their offsets
must be a bijection on positive lengths. Offset zero proves uniqueness.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)

private theorem bit_exists (t : S.Span) (j : ℕ) (hj : j < S.borderLen x t) :
    ∃ i, (p.boundary i).val.1 = t ∧ (p.boundary i).val.2.val = j := by
  unfold borderLen at hj
  split_ifs at hj with he
  · obtain ⟨i, hi⟩ := p.boundary.surjective ⟨⟨t, ⟨j, hj⟩⟩, he⟩
    exact ⟨i, by rw [hi], by rw [hi]⟩
  · omega

private theorem bit_lt (i : slots a ⊕ slots b) :
    (p.boundary i).val.2.val < S.borderLen x (p.boundary i).val.1 := by
  rw [S.len_at]
  exact (p.boundary i).val.2.isLt

structure Pull (f : U.Span → S.Span) : Prop where
  span : ∀ i, f (q.boundary i).val.1 = (p.boundary i).val.1
  bit : ∀ i, (q.boundary i).val.2.val = (p.boundary i).val.2.val

namespace Pull
variable {p q} {f : U.Span → S.Span} (h : p.Pull q f)

include h in
theorem inj {s t : U.Span} (hs : 0 < U.borderLen y s) (ht : 0 < U.borderLen y t) (e : f s = f t) :
    s = t := by
  obtain ⟨i, rfl, hi⟩ := bit_exists q s 0 hs
  obtain ⟨j, rfl, hj⟩ := bit_exists q t 0 ht
  rw [h.span, h.span] at e
  have hb := (h.bit i).symm.trans (hi.trans (hj.symm.trans (h.bit j)))
  have he : p.boundary i = p.boundary j :=
    Subtype.ext (Sigma.ext e ((Fin.heq_ext_iff (congrArg _ e)).mpr hb))
  rw [p.boundary.injective he]

def shift (_ : p.Pull q f) (t : S.Span) : U.Span :=
  if ht : 0 < S.borderLen x t then (q.boundary ((p.border_pos t).mp ht).choose).val.1 else ((0, 0, 0), 0)

theorem shift_pos (t : S.Span) (ht : 0 < S.borderLen x t) :
    0 < U.borderLen y (h.shift t) := by
  rw [shift, dite_eq_left ht]
  exact (q.border_pos _).mpr ⟨_, rfl⟩

theorem left_inv (t : S.Span) (ht : 0 < S.borderLen x t) : f (h.shift t) = t := by
  rw [shift, dite_eq_left ht, h.span]
  exact ((p.border_pos t).mp ht).choose_spec

include h in
theorem pos (s : U.Span) (hs : 0 < U.borderLen y s) : 0 < S.borderLen x (f s) := by
  obtain ⟨i, rfl⟩ := (q.border_pos s).mp hs
  exact (p.border_pos _).mpr ⟨i, (h.span i).symm⟩

theorem right_inv (s : U.Span) (hs : 0 < U.borderLen y s) : h.shift (f s) = s :=
  h.inj (h.shift_pos _ (h.pos s hs)) hs (h.left_inv _ (h.pos s hs))

theorem at_pin (i : slots a ⊕ slots b) :
    h.shift (p.boundary i).val.1 = (q.boundary i).val.1 := by
  rw [← h.span i]
  exact h.right_inv _ ((q.border_pos _).mpr ⟨i, rfl⟩)

theorem length (t : S.Span) (ht : 0 < S.borderLen x t) :
    U.borderLen y (h.shift t) = S.borderLen x t := by
  apply le_antisymm <;> apply le_of_not_gt
  · intro hh
    obtain ⟨i, hi, hj⟩ := bit_exists q _ _ hh
    have hb := p.bit_lt i
    rw [← h.bit i, hj, ← h.span i, hi, h.left_inv t ht] at hb
    exact hb.false
  · intro hh
    obtain ⟨i, hi, hj⟩ := bit_exists p _ _ hh
    have hb := q.bit_lt i
    rw [h.bit i, hj, ← h.at_pin i, hi] at hb
    exact hb.false

end Pull
end Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
end

/-! A destination block advertises its exposed spans by their old local addresses. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (Y : Template F)
  (k z height : ℕ)

abbrev carryRows := max (D.scheme.h + (A.k + A.e)) (Y.scheme.h + (k + A.spanBits Y))

namespace Carry

abbrev Ask := Format.pair (.addr (A.transport Y k).ℓ) (.vec k A.pointer)
abbrev Reply := Format.vec k (.vec (A.spanBits Y) (SpanPlan.header (height + 1) z (A.carryRows Y k)))
abbrev Grid (M : Format) := Format.vec Y.scheme.m (.vec Y.scheme.h M)
abbrev Entry := SpanPlan.entries (height + 1) z (A.carryRows Y k)

def left (i : A.scheme.Span) : B (A.carryRows Y k) :=
  (A.scheme.spanOrd i).castLE (Nat.pow_le_pow_right (by decide) (le_max_left ..))

def right (i : (A.transport Y k).scheme.Span) : B (A.carryRows Y k) :=
  ((A.transport Y k).scheme.spanOrd i).castLE (Nat.pow_le_pow_right (by decide) (le_max_right ..))

def source (s : B D.scheme.m) (v : A.pointer.obj) (b : B (A.spanBits Y)) : A.scheme.Span :=
  ((s, v.2), Fin.ofNat _ b.val)

def reply (x : (Ask A Y k).obj) : (Reply A Y k z height).obj := fun j b =>
  let r := (A.transport Y k).decode x.1
  let w := if r.peer j b = none then r.width j b else 0
  (0, Fin.ofNat _ w, left A Y k (source A Y 0 (x.2 j) b))

end Carry
open Carry

def carryWidth := (Ask A Y k).width + (Reply A Y k z height).width

def carryGate := weightTable (A := Ask A Y k) (D := Reply A Y k z height)
  (reply A Y k z height) (fun _ => (1 : F))

theorem carry_arity : wd (A.carryGate Y k z height).1 + wd (A.carryGate Y k z height).2.1 =
    A.carryWidth Y k z height := by
  simp only [carryGate, carryWidth, weightTable, lookup, wd_word]

abbrev carryInput (p : ℕ) := (A.Requests Y k p).pair (A.transport Y k).format

def carryPrep (p : ℕ) :=
  let n := A.carryRows Y k
  1000 * ((A.carryInput Y k p).width + 2 ^ Y.scheme.m * 2 ^ Y.scheme.h * (1 + A.carryWidth Y k z height) +
    (2 ^ Y.scheme.m + 2 ^ D.scheme.m * 2 ^ z) * 2 ^ n * (110 + 4 * (z + n + height)) ^ 200 +
    SpanPlan.emitCost D.scheme.m Y.scheme.m (height + 1) z n)

def carryCost (A : Attachment D) (Y : Template F) (k p z : ℕ)
    (x y : Wire) (height : ℕ) (W : Rounds.Contraction.Prices F) :=
  A.carryPrep Y k z height p +
    W.shipment (A.transport Y k).format.width D.scheme.m (volume x y D.scheme.m) height
      Y.scheme.m (volume x y Y.scheme.m) height z (height + 1) (A.carryRows Y k)

end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! Exterior span addresses read directly from the relocation tickets. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment.Carry
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p z height : ℕ}
local notation "U" => A.transport Y k
local notation "V" => scheme (A.transport Y k)
local notation "n" => A.carryRows Y k

def ask (x : (A.carryInput Y k p).obj) : (Grid Y (Ask A Y k)).obj :=
  fun v b => (x.2.2 v b, (x.1.2.2 v b).2.2)

def list (x : (Grid Y (Reply A Y k z height)).obj) : SpanPlan.Entries Y.scheme.m (height + 1) z n :=
  fun v j => if h : j.val < 2 ^ (Y.scheme.h + (k + A.spanBits Y)) then
    let t := (V).spanItem v ⟨j.val, h⟩
    x v t.1.2.1 t.1.2.2 t.2
  else (0, 0, 0)

def take (z height : ℕ) (x : (A.carryInput Y k p).obj) :=
  list (A := A) (Y := Y) (k := k) (z := z) (height := height)
    (fun v b => reply A Y k z height (ask x v b))

theorem list_at (x : (Grid Y (Reply A Y k z height)).obj) (t : (V).Span) :
    list x t.1.1 (right A Y k t) = x t.1.1 t.1.2.1 t.1.2.2 t.2 := by
  unfold list
  have ht : (right A Y k t).val < 2 ^ (Y.scheme.h + (k + A.spanBits Y)) := ((V).spanOrd t).isLt
  rw [dite_eq_left ht]
  change (let s := (V).spanItem t.1.1 ((V).spanOrd t); x t.1.1 s.1.2.1 s.1.2.2 s.2) = _
  rw [Scheme.spanItem_spanOrd]

theorem list_cover (x : (Grid Y (Reply A Y k z height)).obj) (v : B Y.scheme.m) (i : B n)
    (hi : 0 < (list x v i).2.1.val) : ∃ t : (V).Span, t.1.1 = v ∧ right A Y k t = i := by
  unfold list at hi
  split at hi
  · rename_i he
    refine ⟨(V).spanItem v ⟨i.val, he⟩, rfl, ?_⟩
    apply Fin.ext
    change ((V).spanOrd _).val = _
    rw [Scheme.spanOrd_spanItem]
  · simp at hi

def pull (R : A.Relocation Y k) (t : (V).Span) : A.scheme.Span :=
  source A Y (R.parent t.1.1) (R.flags t.1.1 t.1.2.1 t.1.2.2) t.2

theorem pull_at (R : A.Relocation Y k) (old : A.format.obj) (t : (V).Span) (s : A.scheme.Span)
    (hk : R.kept old t.1 = some s.1) (hs : t.2 = A.outer Y s.2) : pull R t = s := by
  obtain ⟨v, hv, hp⟩ := Option.map_eq_some_iff.mp (Option.filter_eq_some_iff.mp hk).1
  unfold pull source Relocation.flags
  apply Prod.ext
  · rw [hv]
    exact hp
  · apply Fin.ext
    change t.2.val % 2 ^ A.e = s.2.val
    rw [hs]
    exact Nat.mod_eq_of_lt s.2.isLt

theorem message (Q : A.Query Y k p) (r : (U).format.obj)
    {size : ℕ} (fit : (V).Fits ((U).rows r) size height) (t : (V).Span) :
    let v := take z height (Q.requests, r) t.1.1 (right A Y k t)
    v.1 = 0 ∧ v.2.1.val = (V).borderLen ((U).rows r) t ∧ v.2.2 = left A Y k (pull Q.R t) := by
  have len : (V).borderLen ((U).rows r) t < 2 ^ (height + 1) :=
    (((V).border_le _ t).trans (fit.2 _)).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  unfold take
  rw [list_at]
  refine ⟨rfl, ?_, rfl⟩
  let label := (U).decode (r.2 t.1.1 t.1.2.1)
  let w := if label.peer t.1.2.2 t.2 = none then label.width t.1.2.2 t.2 else 0
  have eq : (V).borderLen ((U).rows r) t = w := by
    unfold Scheme.borderLen Scheme.peer
    simp only [Option.map_eq_none_iff]
    rfl
  change w % 2 ^ (height + 1) = _
  rw [← eq, Nat.mod_eq_of_lt len]

end Unification.OmegaNetworks.Compression.Assembly.Attachment.Carry
end

/-! A destination declaration determines the two lists of span headers. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan
open Coloring

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  {m m' w z n : ℕ}

def family (child : B m' ≃ B m × B z) (take : Entries m' w z n) (v : B m) :
    (Scatter.Family w z n).obj := fun c => take (child.symm (v, c))

def returnTo (child : B m' ≃ B m × B z) (take : Entries m' w z n) : Entries m w z n :=
  fun v => Scatter.run (family child take v)

theorem spec_of_pull {f : U.Span → S.Span} (h : p.Pull q f)
    (child : B U.m ≃ B S.m × B z) (left : S.Span → B n) (right : U.Span → B n)
    (take : Entries U.m w z n)
    (hl : ∀ i, (left i).val = (S.spanOrd i).val) (hr : ∀ i, (right i).val = (U.spanOrd i).val)
    (parent : ∀ t, (child t.1.1).1 = (f t).1.1)
    (message : ∀ t, let v := take t.1.1 (right t)
      v.1 = 0 ∧ v.2.1.val = U.borderLen y t ∧ v.2.2 = left (f t))
    (cover : ∀ v i, 0 < (take v i).2.1.val → ∃ t, t.1.1 = v ∧ right t = i) :
    Spec p q child h.shift (fun _ => 0) left (right ∘ h.shift) (returnTo child take) take := by
  have owner (t) (ht : 0 < S.borderLen x t) : (child (h.shift t).1.1).1 = t.1.1 := by
    rw [parent, h.left_inv t ht]
  have incoming (v i) (hi : 0 < (take v i).2.1.val) :
      ∃ t, 0 < S.borderLen x t ∧ (h.shift t).1.1 = v ∧ right (h.shift t) = i := by
    obtain ⟨s, rfl, rfl⟩ := cover v i hi
    rw [(message s).2.1] at hi
    exact ⟨f s, h.pos s hi, by rw [h.right_inv s hi], by rw [h.right_inv s hi]⟩
  have msg (t) (ht : 0 < S.borderLen x t) :
      let v := take (h.shift t).1.1 (right (h.shift t))
      v.1 = 0 ∧ v.2.1.val = S.borderLen x t ∧ v.2.2 = left t := by
    simpa only [h.left_inv t ht, h.length t ht] using message (h.shift t)
  have source (v i) (hi : 0 < (returnTo child take v i).2.1.val) :
      ∃ t, 0 < S.borderLen x t ∧ t.1.1 = v ∧ left t = i ∧
        returnTo child take v i = ((child (h.shift t).1.1).2, (take (h.shift t).1.1 (right (h.shift t))).2) := by
    obtain ⟨c, j, hj, hk, he⟩ := Scatter.origin (family child take v) i hi
    obtain ⟨t, ht, hv, hj'⟩ := incoming _ _ hj
    have eq : child (h.shift t).1.1 = (v, c) := (congrArg child hv).trans (child.apply_symm_apply _)
    refine ⟨t, ht, (owner t ht).symm.trans (congrArg Prod.fst eq), ?_, ?_⟩
    · rw [← (msg t ht).2.2, hv, hj']
      exact hk
    · rw [eq, hv, hj']
      exact he
  refine ⟨owner, fun i => ⟨(h.at_pin i).symm, by simpa using h.bit i⟩, ?_, ?_, ?_, msg, ?_, incoming⟩
  · intro i j _ _ _ he
    change (left i).val < (left j).val
    rwa [hl, hl]
  · intro i j _ _ _ he
    left
    change (right (h.shift i)).val < (right (h.shift j)).val at he
    rwa [hr, hr] at he
  · intro t ht
    let c := (child (h.shift t).1.1).2
    have he : child.symm (t.1.1, c) = (h.shift t).1.1 := by
      rw [← owner t ht]
      exact child.symm_apply_apply _
    have hm := msg t ht
    have hv : 0 < (returnTo child take t.1.1 (left t)).2.1.val := by
      rw [← hm.2.2, ← he]
      apply Scatter.positive (family child take t.1.1) c (right (h.shift t))
      unfold family
      rw [he, hm.2.1]
      exact ht
    obtain ⟨s, hs, ho, hl', hi⟩ := source _ _ hv
    have eq : s = t := S.ext_span ho (Fin.ext ((hl s).symm.trans ((congrArg Fin.val hl').trans (hl t))))
    subst s
    rw [hi]
    exact ⟨rfl, hm.2⟩
  · intro v i hi
    obtain ⟨t, ht, hv, hj, _⟩ := source v i hi
    exact ⟨t, ht, hv, hj⟩

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-! Running a single scatter at each parent. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.SpanPlan
open Coloring

def returnBudget (m m' w z n : ℕ) :=
  (2 ^ m' + 2 ^ m * 2 ^ z) * 2 ^ n * (110 + 4 * (z + n + w)) ^ 200

variable (F : Type) [Field F] {m m' w z n : ℕ} (child : B m' ≃ B m × B z)
local notation "H" => entries (w + 1) z n
local notation "I" => Format.vec m' H
local notation "P" => Format.vec m (Scatter.Family (w + 1) z n)
local notation "O" => Ports m m' H H
local notation "Bgt" => returnBudget m m' w z n

private theorem cap_header : (header (w + 1) z n).width ≤ (110 + 4 * (z + n + w)) ^ 200 := by
  calc
    _ ≤ 110 + 4 * (z + n + w) := by rw [header, Format.width_pair, Format.width_pair, Format.width_addr z, Format.width_addr (w + 1), Format.width_addr n]; omega
    _ ≤ _ := by exact Nat.le_self_pow (by decide) _

theorem return_width : (I).width ≤ Bgt := by
  simp only [entries, Format.width_vec, returnBudget, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) cap_header

private theorem family_width : (P).width ≤ Bgt := by
  simp only [Scatter.Family, entries, Format.width_vec, returnBudget, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) cap_header

theorem return_net : Circuit F I O (fun x => (returnTo child x, x)) (16 * Bgt) := by
  let budget := 2 ^ (Scatter.depth z n) * (110 + 4 * (z + n + w)) ^ 200
  have one : Circuit F (Scatter.Family (w + 1) z n) H Scatter.run budget := by
    obtain ⟨c, hc, ht⟩ := Scatter.cheap F (w + 1) z n
    apply hc.mono
    calc
      _ ≤ 2 ^ (Scatter.depth z n) * (100 + (4 + 3 * (z + n + (w + 1)))) ^ 200 := (Nat.le_add_left _ _).trans ht
      _ ≤ budget := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have split : Circuit F I P (family child) ((I).width + 2 * (P).width) := by
    exact Circuit.project (fun i => (child.symm (i.1, i.2.1), i.2.2)) (fun _ _ => rfl)
  have move := (split.comp (Circuit.map _ (fun _ : B m => one))).pair (Circuit.id F I)
  have hw : 2 ^ m * budget ≤ 2 * Bgt := by
    simp only [budget, Scatter.depth, returnBudget, pow_add, pow_one]
    rw [show ∀ v : ℕ, 2 ^ m * (2 * (2 ^ z * 2 ^ n) * v) = 2 * ((2 ^ m * 2 ^ z) * 2 ^ n * v) by intro v; ac_rfl]
    gcongr
    exact Nat.le_add_left ..
  have hi : (I).width ≤ Bgt := return_width
  have hp : (P).width ≤ Bgt := family_width
  exact move.mono (by omega)

end Unification.OmegaNetworks.Compression.Assembly.SpanPlan
end

/-! # Correctness of the two fragment orders -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Merge
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj)

abbrev skip (q : S.Span) := start S r q.1 q.2

private theorem left_order (t u : S.Span) (h : S.spanOrd t < S.spanOrd u) :
    pos S r false t < pos S r false u := by
  simpa [pos, slot, cat, Scheme.rowIndex_lt, Scheme.spanOrd, Scheme.row] using h

private theorem right_order (t u : S.Span) (ht : 0 < S.borderLen r t) (hu : 0 < S.borderLen r u)
    (he : t.1.1 = u.1.1) (h : pos S r true t < pos S r true u) :
    (scheme S).spanOrd (span S r t) < (scheme S).spanOrd (span S r u) ∨
      (span S r t = span S r u ∧ skip S r t + S.borderLen r t ≤ skip S r u) := by
  obtain ⟨v, i⟩ := t
  obtain ⟨w, j⟩ := u
  simp only [pos, slot, cat, Scheme.rowIndex_lt, ite_true] at h
  have go : v.2.1 < w.2.1 ∨ v.2.1 = w.2.1 ∧
      (v.2.2 < w.2.2 ∨ v.2.2 = w.2.2 ∧ band S r v i < band S r w j) →
      (scheme S).spanOrd (span S r (v, i)) < (scheme S).spanOrd (span S r (w, j)) := by
    intro h
    simpa [Scheme.spanOrd, Scheme.row, Scheme.rowIndex_lt, span] using h
  rcases h with h|⟨a, h|⟨b, h|⟨c, h⟩⟩⟩
  · exact .inl (go (.inl h))
  · exact .inl (go (.inr ⟨a, .inl h⟩))
  · exact .inl (go (.inr ⟨a, .inr ⟨b, h⟩⟩))
  · have he' : v = w := Prod.ext he (Prod.ext a b)
    subst w
    have border (q : S.Span) (hq : 0 < S.borderLen r q) : S.peer r q = none := by
      by_contra hh; simp [Scheme.borderLen, hh] at hq
    refine .inr ⟨Prod.ext rfl c, ?_⟩
    rw [Scheme.borderLen, ite_eq_left (border _ ht)]
    exact ordered S r (border _ ht) (border _ hu) c h

variable [Field F] {x y : Wire} {D : Template F} {data : D.format.obj}
  {P : Rounds.Board F x y D.scheme.h} (p : D.Presents data P)
  (hl : ∀ e, P.diagram.source e ≠ P.diagram.target e) (hk : D.scheme.k = 0)

theorem boundary (i : slots x ⊕ slots y) :
    let a := (p.pres.boundary i).val
    let b := ((present p hl hk).pres.boundary i).val
    b.1 = span D.scheme data.1 a.1 ∧ b.2.val = skip D.scheme data.1 a.1 + a.2.val := by
  cases i with
  | inl i => exact ends p hl hk (.inl (.inl i))
  | inr i => exact ends p hl hk (.inr (.inl i))

include p hl hk in
theorem load (i : B D.scheme.m) :
    (scheme D.scheme).load (rows D.scheme data.1) i = D.scheme.load data.1 i := by
  let e := ((present p hl hk).pres.boundary.symm.trans p.pres.boundary)
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv e
  intro a
  obtain ⟨t, rfl⟩ := (present p hl hk).pres.boundary.surjective a
  have he := congrArg (fun p => p.1.1) (boundary p hl hk t).1
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact Iff.of_eq (congrArg (· = i) he)

theorem spec {w K V : ℕ} (fit : D.scheme.Fits data.1 V K) (hw : K < w) :
    SpanPlan.Spec p.pres (present p hl hk).pres (Match.rowIndex D.scheme.m 0)
      (span D.scheme data.1) (skip D.scheme data.1) (pos D.scheme data.1 false) (pos D.scheme data.1 true)
      ((program D.scheme w).send data.1) ((program D.scheme w).take data.1) := by
  let S := D.scheme
  let r := data.1
  have width (q : S.Span) : S.borderLen r q < 2 ^ w := (S.border_le r q).trans_lt
    ((fit.2 _).trans_lt (Nat.pow_lt_pow_right (by decide) hw))
  rw [send, take]
  refine ⟨?_, boundary p hl hk, fun t u _ _ _ => left_order _ _ t u, right_order S r, ?_, ?_, ?_, ?_⟩
  · intro t _; rw [no_suffix]; rfl
  · intro t _
    rw [row_entry, no_suffix]
    exact ⟨rfl, Nat.mod_eq_of_lt (width t), rfl⟩
  · intro t _
    change let a := list S r w true t.1.1 (pos S r true t)
      a.1 = 0 ∧ a.2.1.val = S.borderLen r t ∧ a.2.2 = pos S r false t
    rw [row_entry]
    exact ⟨rfl, Nat.mod_eq_of_lt (width t), rfl⟩
  · exact row_cover S r w false
  · exact row_cover S r w true

end Unification.OmegaNetworks.Compression.Assembly.Merge
end

/-! # Implementing the span merge as an exact layer transformation -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Merge
open Coloring Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (L : Layer F x y)
  (hl : L.Loopless) (hk : L.template.scheme.k = 0)

local notation "D" => L.template
local notation "S" => L.template.scheme
local notation "m" => L.template.scheme.m

/-- The layer changes its presentation and dictionary while preserving
the state, the board and the space allocated for exterior bits. -/
abbrev layer : Layer F x y where
  template := template (D)
  volume := L.volume
  height := L.height
  State := L.State
  board := L.board
  data i := record (D) (L.data i)
  presents i := present (L.presents i) (hl i) hk
  fits i := by
    have he := funext (load (L.presents i) (hl i) hk)
    change (scheme (S)).Fits (rows (S) (L.data i).1) _ _
    unfold Scheme.Fits
    rw [he]
    exact L.fits i

theorem ready {g T : ℕ} {H θ : ℝ} (h : L.Ready g T H θ) :
    (layer L hl hk).Ready g T H θ := h

theorem loopless : (layer L hl hk).Loopless := hl

abbrev script := program (S) (L.height + 1)

theorem supplies (i : L.State) :
    (L.presents i).pres.Supplies ((layer L hl hk).presents i).pres
      (L.fits i) ((layer L hl hk).fits i) ((script L).commands (L.data i).1) := by
  have hd := spec (L.presents i) (hl i) hk (L.fits i) (Nat.lt_succ_self _)
  have h := hd.supplies (L.fits i) ((layer L hl hk).fits i)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  simp only [Equiv.symm_apply_apply] at h
  exact h

variable (W : Contraction.Prices F)

def controlCost := 20 * (D).format.width + (4 * cost (D) +
  (4 * ((D).format.width + 2 * (S).format.width) + SpanProgram.cost (S) 0 (L.height + 1) (dim (S))))

def layerCost := controlCost L + W.shipment (template (D)).format.width
  m L.volume L.height m L.volume L.height 0 (L.height + 1) ((S).h + dim (S))

variable {u : ℕ} {A : Set (Table F)} (hu : 3 ≤ u)
  (size : SpanProgram.size L.template.scheme 0 (L.height + 1) (dim L.template.scheme) ≤ u)
  (gate : (script L).gate ∈ A)

include hu size gate in
private theorem controls :
    Computes F u A (D).format
      ((template (D)).format.pair (Payload.Script m m 0 (L.height + 1) ((S).h + dim (S))))
      L.data (fun i => (record (D) (L.data i), (script L).commands (L.data i).1))
      (fun _ => 1) (controlCost L) := by
  have rows : Circuit F (D).format (S).format Prod.fst ((D).format.width + 2 * (S).format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have metaNet := Map.circuit (L := A) hu (record_net (D))
  have cmd := (Map.circuit (L := A) hu rows).comp ((script L).action hu size gate)
  have h := Computes.pair hu (Computes.of_map (x := L.data) (y := record (D) ∘ L.data) metaNet (fun _ => rfl))
    (Computes.of_map (x := L.data) (y := fun i => (script L).commands (L.data i).1) cmd (fun _ => rfl))
  simp only [mul_one] at h
  exact h

include hu size gate in
theorem transforms (hm : 1 ≤ m) (ht : (L.height + 1) * (2 ^ m + 2 ^ m) < 2 ^ W.w) :
    Transforms F u A L.snapshot (layer L hl hk).snapshot (layerCost L W) := by
  let J := L.State × Val x × Val y
  let Q := layer L hl hk
  have hp := (controls L hu size gate).restrict (fun i : J => i.1)
  have hs := W.ship (p := 0) (k := L.height) (k' := L.height)
    (V := L.volume) (V' := L.volume) hu hm hm (by simpa using ht)
    (y := fun i : J => Q.data i.1) (cmd := fun i : J => (script L).commands (L.data i.1).1)
    (f := fun i : J => (L.encoding.frame i.1 i.2.1 i.2.2).2)
    (g := fun i : J => (Q.encoding.frame i.1 i.2.1 i.2.2).2)
    hp (fun i b => (supplies L hl hk i.1).carries i.2.1 i.2.2 b)
  exact Transforms.deterministic id (fun _ => rfl) hs

end Unification.OmegaNetworks.Compression.Assembly.Merge
end

/-! The commands generated by the relocation agree with the named boundaries. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment.Carry
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p z height : ℕ}
local notation "U" => A.transport Y k
local notation "n" => A.carryRows Y k

def peer {m m' z : ℕ} (child : B m' ≃ B m × B z) (i : B (m + z)) :=
  (Match.rowIndex m' z).symm (child.symm (Match.rowIndex m z i), 0)

variable (child : B Y.scheme.m ≃ B D.scheme.m × B z)

def commands (height : ℕ) (i : (A.carryInput Y k p).obj) :
    (Payload.Script D.scheme.m Y.scheme.m z (height + 1) n).obj :=
  let t := take z height i
  SpanPlan.emit (peer child) (SpanPlan.returnTo child t, t)

variable {x y : Wire} {v v' : ℕ} (Q : A.Query Y k p) (X : A.Data x y v) (Z : Data (A.transport Y k) x y v')

def Preserved : Prop := ∀ i, let j := (Z.q.pres.boundary i).val; let t := (X.q.pres.boundary i).val
  Q.R.kept Q.old j.1.1 = some t.1.1 ∧ j.1.2 = A.outer Y t.1.2 ∧ j.2.val = t.2.val

theorem supplies (hx : X.Fits height) (hz : Z.Fits height)
    (parent : ∀ i, Q.R.parent i = (child i).1) (ok : Preserved Q X Z) :
    X.q.pres.Supplies Z.q.pres hx hz (commands child height (Q.requests, Z.raw)) := by
  have h : X.q.pres.Pull Z.q.pres (pull Q.R) :=
    ⟨fun i => pull_at Q.R Q.old _ _ (ok i).1 (ok i).2.1, fun i => (ok i).2.2⟩
  have spec := SpanPlan.spec_of_pull h child (left A Y k) (right A Y k)
    (take z height (Q.requests, Z.raw)) (fun _ => rfl) (fun _ => rfl)
    (fun t => (parent t.1.1).symm) (message Q _ hz) (list_cover _)
  exact spec.supplies hx hz (Nat.lt_succ_self _) (Nat.lt_succ_self _)

end Unification.OmegaNetworks.Compression.Assembly.Attachment.Carry
end

/-! Wiring the relocation records into a single dictionary and two prefix scans. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment.Carry
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p z height : ℕ}
local notation "U" => A.transport Y k
local notation "N" => A.carryRows Y k
local notation "X" => A.carryInput Y k p
local notation "I" => Ask A Y k
local notation "O" => Reply A Y k z height
local notation "T" => Format.vec Y.scheme.m (Entry A Y k z height)
local notation "C" => Payload.Script D.scheme.m Y.scheme.m z (height + 1) N

private theorem ask_net : Circuit F X (Grid Y I) ask ((X).width + 2 * (Grid Y I).width) := by
  let tap : (Grid Y I).pins → (X).pins
    | (v, b, .inl i) => .inr (.inr (v, b, i))
    | (v, b, .inr i) => .inl (.inr (.inr (v, b, .inr (.inr i))))
  exact Circuit.project tap (by rintro _ ⟨v, b, i|i⟩ <;> rfl)

private theorem list_net : Circuit F (Grid Y O) T list ((Grid Y O).width + 34 * (T).width) := by
  let H := SpanPlan.header (height + 1) z N
  apply Window.Tile.project_const
  rintro ⟨v, j, i⟩
  by_cases h : j.val < 2 ^ (Y.scheme.h + (k + A.spanBits Y))
  · let t := (U).scheme.spanItem v ⟨j.val, h⟩
    refine .inl ⟨(v, t.1.2.1, t.1.2.2, t.2, i), ?_⟩
    intro x
    change H.code (list x v j) i = _
    rw [list, dite_eq_left h]
    rfl
  · refine .inr ⟨H.code (0, 0, 0) i, ?_⟩
    intro x
    change H.code (list x v j) i = _
    rw [list, dite_eq_right h]

omit [Field F] in
private theorem grid_width (R : Format) : (Grid Y R).width = 2 ^ Y.scheme.m * 2 ^ Y.scheme.h * R.width := by
  rw [Grid, Format.width_vec, Format.width_vec, mul_assoc]

theorem prepare {J : Type*} {u : ℕ} {L : Set (Table F)}
    (child : B Y.scheme.m ≃ B D.scheme.m × B z) (x : J → (X).obj)
    (hu : 3 ≤ u) (hw : A.carryWidth Y k z height ≤ u) (hg : A.carryGate Y k z height ∈ L) :
    Computes F u L X (.pair (U).format C) x (fun i => ((x i).2, commands child height (x i)))
      (fun _ => 1) (A.carryPrep Y k z height p) := by
  let r := SpanPlan.returnBudget D.scheme.m Y.scheme.m height z N
  let e := SpanPlan.emitCost D.scheme.m Y.scheme.m (height + 1) z N
  let a := 2 ^ Y.scheme.m * 2 ^ Y.scheme.h
  have one : Map F u L I O (reply A Y k z height) (1 + (I).width + (O).width) :=
    Kernel.lookup hw hg
  have all := Map.vec _ (fun _ : B Y.scheme.m => Map.vec _ (fun _ : B Y.scheme.h => one))
  have start := Map.circuit (L := L) hu (ask_net (A := A) (Y := Y) (k := k) (p := p))
  have end' := (list_net (A := A) (Y := Y) (k := k) (z := z) (height := height)).comp
    ((SpanPlan.return_net F (w := height) (n := N) child).comp (SpanPlan.emit_net (peer child) F))
  have map' := (start.comp all).comp (Map.circuit hu end')
  have cmd := Computes.of_map (x := x) (y := fun i => commands child height (x i)) map' (fun _ => rfl)
  have back : Circuit F X (U).format Prod.snd ((X).width + 2 * (U).format.width) :=
    Circuit.project Sum.inr (fun _ _ => rfl)
  have keep := Computes.of_map (x := x) (L := L) (Map.circuit hu back) (fun _ => rfl)
  have both := keep.pair hu cmd
  simp only [mul_one] at both
  refine both.mono ?_
  have he : (T).width ≤ r := SpanPlan.return_width
  have hy : (U).format.width ≤ (X).width :=
    (Nat.le_add_left _ _).trans_eq (Format.width_pair (A.Requests Y k p) (U).format).symm
  rw [grid_width, grid_width, ← mul_assoc (2 ^ Y.scheme.m)]
  change 20 * (X).width + (4 * ((X).width + 2 * (U).format.width)+
    (4 * ((X).width + 2 * (a * (I).width)) + a * (1 + (I).width + (O).width)+
    4 * (a * (O).width + 34 * (T).width + (16 * r + e)))) ≤
    1000 * ((X).width + a * (1 + ((I).width + (O).width)) + r + e)
  simp only [mul_add, mul_one]
  omega

end Unification.OmegaNetworks.Compression.Assembly.Attachment.Carry
end

/-! # Transporting exterior bits through a change of attachment -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Coloring

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p z height : ℕ}
  {x y : Wire} {v v' u : ℕ} {L : Set (Table F)} {W : Rounds.Contraction.Prices F}

theorem carry {I : Type*} (Q : I → A.Query Y k p) (X : I → A.Data x y v)
    (Z : I → Data (A.transport Y k) x y v')
    (hx : ∀ i, (X i).Fits height) (hz : ∀ i, (Z i).Fits height)
    (child : B Y.scheme.m ≃ B D.scheme.m × B z)
    (new : ∀ i, (Z i).raw = (Q i).result)
    (parent : ∀ i t, (Q i).R.parent t = (child t).1)
    (pins : ∀ i, Carry.Preserved (Q i) (X i) (Z i))
    (hu : 3 ≤ u) (hm : 1 ≤ D.scheme.m) (hm' : 1 ≤ Y.scheme.m)
    (ht : 2 ^ z * ((height + 1) * (2 ^ D.scheme.m + 2 ^ Y.scheme.m)) < 2 ^ W.w)
    (hw : A.carryWidth Y k z height ≤ u) (gate : A.carryGate Y k z height ∈ L) :
    Computes F u L ((A.carryInput Y k p).pair (payload x y height D.scheme.m))
      ((A.transport Y k).port x y height)
      (fun i : I × Val x × Val y => (((Q i.1).requests, (Q i.1).result), (X i.1).data (hx i.1) i.2.1 i.2.2))
      (fun i => ((Z i.1).raw, (Z i.1).data (hz i.1) i.2.1 i.2.2))
      (fun _ => 1) (A.carryCost Y k p z x y height W) := by
  let src (i : I × Val x × Val y) : (A.carryInput Y k p).obj := ((Q i.1).requests, (Z i.1).raw)
  let a (i : I × Val x × Val y) := (X i.1).data (hx i.1) i.2.1 i.2.2
  let b (i : I × Val x × Val y) := (Z i.1).data (hz i.1) i.2.1 i.2.2
  have prep := Carry.prepare child src hu hw gate
  have ok (i : I) := Carry.supplies child (Q i) (X i) (Z i) (hx i) (hz i) (parent i) (pins i)
  have run := W.ship (f := a) (g := b) hu hm hm' (by simpa only [max_self] using ht) prep
    (fun i out => (ok i.1).carries i.2.1 i.2.2 out)
  simp only [← new]
  exact run

end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-!
# Cost of merging the restored layer

Charge global address comparisons once per host. The block charge
uses only local labels and widths, and the coefficient on exterior
volume is independent of the label alphabet.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Merge
open Rounds Rounds.Contraction BatchDescent.Phase

variable (i : Restore.Measure)
private abbrev sites := i.m + i.l
private abbrev bits := i.h + i.snd + 1
private abbrev lanes := 5 + (1 + i.A.e)
private abbrev rank := i.h + lanes i
private abbrev label := (Restore.script i.A.scheme).width

private def gateSize := label i + i.h + 2 * 2 ^ (lanes i) * (bits i + rank i)

private def hostCost := 776 * sites i + 1224 + 8 * (100 + sites i + 8) ^ 24 + 560 * bits i

private def blockCost :=
  285 * label i + 289 + 137 * i.h + 26 * 2 ^ (lanes i) * (bits i + rank i) +
    8 * 2 ^ (lanes i) * (100 + (2 * rank i + bits i)) ^ 140 + 840 * 2 ^ (lanes i) * bits i

private theorem costs {x y : Wire} (L : Layer i.F x y) (u : ℕ)
    (ht : L.template = (Restore.result i.A i.N i.r i.s u).sweep) (hh : L.height = i.h + i.snd) :
    SpanProgram.size L.template.scheme 0 (L.height + 1) (dim L.template.scheme) = gateSize i ∧
    controlCost L + 4 * (template L.template).format.width =
      2 ^ (sites i) * hostCost i + 2 ^ (sites i + i.h) * blockCost i := by
  have hm : L.template.scheme.m = sites i := by rw [ht]
  have hH : L.template.scheme.h = i.h := by rw [ht]
  have hd : L.template.scheme.d = 3 := by rw [ht]
  have he : dim L.template.scheme = lanes i := by
    rw [ht]; change 0 + (3 + 2 + (1 + i.A.e)) = _; rw [zero_add]
  have hL : L.template.scheme.ℓ = label i := by rw [ht]
  have hc : L.template.count = label i := by rw [ht]
  have hbits : L.height + 1 = bits i := by rw [hh]
  constructor
  · simp only [SpanProgram.size_eq, hL, hbits, he, hH, pow_zero, zero_add, gateSize, rank]; rfl
  have width : (template L.template).format.width =
      2 ^ (sites i) * (8 * (sites i + 2) + 2 + 2 ^ i.h * (label i + 24 + label i)) := by
    rw [Template.width]
    change 2 ^ L.template.scheme.m *
      (2 ^ L.template.scheme.d * (L.template.scheme.m + 2) + 2 +
        2 ^ L.template.scheme.h * ((scheme L.template.scheme).ℓ + L.template.count)) = _
    rw [label_width, hm, hd, hH, hL, hc]
    rfl
  unfold controlCost cost
  rw [width, Template.width, SpanProgram.price, SpanPlan.emit_price]
  have form : L.template.scheme.format.width =
      2 ^ L.template.scheme.m * (2 ^ L.template.scheme.d * L.template.scheme.m +
        2 ^ L.template.scheme.h * L.template.scheme.ℓ) := by
    simp [Scheme.format, Fmt.rows]
  rw [form, he, hL, hc, hbits, hm, hH, hd]
  simp only [hostCost, blockCost, rank, zero_add, add_zero, pow_add, pow_zero,
    show 2 ^ 3 = 8 by decide]
  generalize (100 + sites i + 8) ^ 24 = a, (100 + (2 * (i.h + lanes i) + bits i)) ^ 140 = b
  ring

private def outer := 1000 + i.c.W + (i.h + i.snd) + (i.h + i.snd) + bits i + rank i
private def long := outer i + sites i + sites i + i.c.w + i.c.w ^ i.c.power
private def host (j : ℕ) := 2 ^ i.l * (hostCost i + 2 * (long i) ^ j + 2 * (outer i) ^ j)
private def block (j : ℕ) := 2 ^ i.l * (blockCost i + 2 * 2 ^ (lanes i) * (outer i) ^ j)

private theorem certificate : ∃ j, ∀ (i : Restore.Measure) {x y : Wire} (L : Layer i.F x y) (u : ℕ),
    L.template = (Restore.result i.A i.N i.r i.s u).sweep →
    L.volume = Attachment.volume x y (i.m + i.l) → L.height = i.h + i.snd →
    layerCost L i.c ≤ 2 ^ i.m * host i j + 2 ^ (i.m + i.h) * block i j + (wd x + wd y) * (2 * (outer i) ^ j) := by
  obtain ⟨j, hj⟩ := Prices.shipment_bound
  refine ⟨j, fun i {x y} L u ht hv hh => ?_⟩
  let w := (template L.template).format.width
  have hm : L.template.scheme.m = sites i := by rw [ht]
  have hH : L.template.scheme.h = i.h := by rw [ht]
  have he : dim L.template.scheme = lanes i := by
    rw [ht]; change 0 + (3 + 2 + (1 + i.A.e)) = _; rw [zero_add]
  have hc := (costs i L u ht hh).2
  have h := hj i.F i.c w (sites i) L.volume (i.h + i.snd) (sites i) L.volume (i.h + i.snd)
    0 (bits i) (rank i)
  simp only [add_zero, pow_zero, mul_one] at h
  unfold layerCost
  rw [he, hm, hH, hh]
  refine (Nat.add_le_add_left h _).trans_eq ?_
  rw [←add_assoc, ←add_assoc, hc]
  change 2 ^ (sites i) * hostCost i + 2 ^ (sites i + i.h) * blockCost i +
    (2 ^ (sites i) + 2 ^ (sites i)) * ((long i) ^ j + 2 ^ (rank i) * (outer i) ^ j) +
      (L.volume + L.volume) * (outer i) ^ j = _
  rw [hv]
  unfold host block sites rank Attachment.volume
  simp only [pow_add]
  ring

open Restore.Measure

private theorem sizes : Fast gateSize ∧ Slow hostCost ∧ Fast blockCost ∧ Fast (fun i => 2 ^ (lanes i)) := by
  have a : Fast bits := small_num fun i => by unfold bits Restore.Measure.outer; omega
  have b : Fast (fun i => 2 ^ (lanes i)) := by
    have hh : Fast (fun i => 2 ^ (1 + i.A.e)) := lines.mono fun i =>
      Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
    exact Poly.exp_add (f := fun _ => 5) (constant 32) hh
  have c : Fast rank := height.add b.of_exp
  have d : Slow sites := hosts.add hardware.slow
  have C := constant
  have L j := (constant j).slow
  refine ⟨(script_size.add height).add (((C 2).mul b).mul (a.add c)), ?_, ?_, b⟩
  · have t := ((L 776).mul d).add (L 1224)
    exact (t.add ((L 8).mul ((((L 100).add d).add (L 8)).pow 24))).add ((L 560).mul a.slow)
  · have t := (((C 285).mul script_size).add (C 289)).add ((C 137).mul height)
    have y := ((C 26).mul b).mul (a.add c)
    have z := ((C 8).mul b).mul (((C 100).add (((C 2).mul c).add a)).pow 140)
    exact ((t.add y).add z).add (((C 840).mul b).mul a)

private theorem bounds (j : ℕ) :
    Slow (fun i => host i j) ∧ Fast (fun i => block i j) ∧ Poly Restore.Measure.outer (fun i => 2 * (outer i) ^ j) := by
  have s : Poly Restore.Measure.outer outer := by
    have t := (Poly.const two 5).mul (Poly.of_le two (fun _ => le_rfl))
    apply t.mono
    intro i
    unfold outer bits rank lanes Restore.Measure.outer Restore.Measure.n Restore.lineBits
    omega
  have sf : Fast outer := s.grow small
  have r : Slow long := by
    have t := (constant 8).slow.mul (Poly.of_le long_two (fun _ => le_rfl))
    apply t.mono
    intro i
    have h := i.small
    have h' := Nat.zero_le (i.c.w ^ i.c.power)
    unfold long outer bits rank lanes sites Restore.Measure.long
    unfold Restore.Measure.outer Restore.Measure.n Restore.lineBits at h
    omega
  have C := constant 2
  have h := sizes
  exact ⟨Restore.Measure.copies.slow.mul ((h.2.1.add (C.slow.mul (r.pow j))).add (C.slow.mul (sf.slow.pow j))),
    Restore.Measure.copies.mul (h.2.2.1.add ((C.mul h.2.2.2).mul (sf.pow j))), (Poly.const two 2).mul (s.pow j)⟩

/-- A common polynomial suffices for labeling, control and transport. -/
theorem price : ∃ K, ∀ (i : Restore.Measure) {x y : Wire} (L : Layer i.F x y) (u : ℕ),
    L.template = (Restore.result i.A i.N i.r i.s u).sweep →
    L.volume = Attachment.volume x y (i.m + i.l) → L.height = i.h + i.snd →
    SpanProgram.size L.template.scheme 0 (L.height + 1) (dim L.template.scheme) ≤ i.short ^ K ∧
    layerCost L i.c ≤ 2 ^ i.m * i.long ^ K + 2 ^ (i.m + i.h) * i.short ^ K + (wd x + wd y) * i.outer ^ K := by
  obtain ⟨j, hj⟩ := certificate
  obtain ⟨f, hf⟩ := sizes.1.bound
  obtain ⟨t, ht⟩ := (bounds j).1.bound
  obtain ⟨s, hs⟩ := (bounds j).2.1.bound
  obtain ⟨o, ho⟩ := (bounds j).2.2.bound
  refine ⟨f + t + s + o, fun i {x y} L u h hv hh => ?_⟩
  have hl := i.long_two
  have hb := i.short_two
  have he := i.two
  rw [(costs i L u h hh).1]
  refine ⟨(hf i).trans (Nat.pow_le_pow_right (by omega) (by omega)), (hj i L u h hv hh).trans ?_⟩
  gcongr
  · exact (ht i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (hs i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (ho i).trans (Nat.pow_le_pow_right (by omega) (by omega))

end Unification.OmegaNetworks.Compression.Assembly.Merge
end

/-! # Transferring the exterior after a change of host or station -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Case.Child
open Assembly Coloring Width
variable {κ : Type} [Field κ] {b d B : ℕ} {N : (i : Case κ b d B) → Template i.F}
  {δ j p z : Case κ b d B → ℕ} (h : Child N δ) (hj : Short (fun i => 2 ^ j i))
  (hp : Short (fun i => 2 ^ p i)) (hz : Short (fun i => 2 ^ z i))
local notation "I" => Case κ b d B

private theorem loadsShort : Short (fun i : I => i.payload) :=
  (Poly.of_le base_two (fun i : I => by
    unfold base Contraction.base
    have := Nat.zero_le (2 ^ i.r)
    have := Nat.zero_le (2 ^ i.A.k)
    have := Nat.zero_le (2 ^ i.A.e)
    have := Nat.zero_le (2 ^ i.T.scheme.e)
    omega)).grow base_short

include h hj in
private theorem rowLog : Short (fun i : I => i.A.carryRows (N i) (j i)) := by
  have a : Short (fun i : I => i.height + (i.A.k + i.A.e)) := levels.short.add (stations.short.of_exp.add ports.short.of_exp)
  have v := ((levels.short.mono h.extent).add (hj.of_exp.add (expMax ports.short h.spans).of_exp))
  exact (a.add v).mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

include h hj in
private theorem rowCount : Row (fun i : I => 2 ^ i.A.carryRows (N i) (j i)) := by
  have a : Row (fun i : I => 2 ^ i.height * 2 ^ (i.A.k + i.A.e)) :=
    (Short.block (stations.short.exp_add ports.short)).blocks
  have v := h.layer (Short.block (hj.exp_add (expMax ports.short h.spans)))
  refine (a.add v).mono fun i => ?_
  unfold Attachment.carryRows
  rw [← pow_add, ← pow_add]
  rcases le_total (i.height + (i.A.k + i.A.e)) ((N i).scheme.h + (j i + i.A.spanBits (N i))) with a|a
  · rw [max_eq_right a]; exact Nat.le_add_left ..
  · rw [max_eq_left a]; exact Nat.le_add_right ..

include h hj hz in
theorem carryWidth : Short (fun i : I => i.A.carryWidth (N i) (j i) (z i) i.payload) := by
  have ptr : Short (fun i : I => i.A.pointer.width) := pair bit (pair (addr levels.short) (addr stations.short.of_exp))
  have req := pair (addr (h.transport hj)) (vec hj ptr)
  have rep := pair (addr hz.of_exp) (pair (addr (loadsShort.add (short_const 1))) (addr (h.rowLog hj)))
  exact req.add (vec hj (vec (expMax ports.short h.spans) rep))

include h in
private theorem bothHosts {f : I → ℕ} (hf : Row f) :
    Cost (fun i => (2 ^ i.m + 2 ^ (N i).scheme.m) * f i) := by
  simpa only [add_mul] using hf.hosts.add (h.cost hf)

include h hj hz in
private theorem emit : Cost (fun i : I => SpanPlan.emitCost i.m (N i).scheme.m (i.payload + 1) (z i)
    (i.A.carryRows (N i) (j i))) := by
  have w : Short (fun i : I => i.payload + 1) := loadsShort.add (short_const 1)
  have rows := h.rowCount hj
  have exp := rows.mul hz.block
  have size := ((short_const 100).add (((((short_const 2).mul (h.rowLog hj)).add hz.of_exp).add w))).pow 140
  have work := h.bothHosts (exp.mul (Short.block size))
  have entry := pair (addr hz.of_exp) (pair (addr w) (pair (addr w) (addr w)))
  have records : Row (fun i : I => (Format.vec (i.A.carryRows (N i) (j i))
      (Fragments.Entry (i.payload + 1) (z i))).width) :=
    (rows.mul (Short.block entry)).mono fun _ => (Format.width_vec ..).le
  have unit := (Short.long (addr w)).row
  have lengths := (Short.long (vec hz (addr w))).row
  have tab := pack unit (pack lengths records)
  have grid := pack (parent.vector tab) (h.vector tab)
  have ll := pack (parent.vector unit) (parent.vector lengths)
  have lr := pack (h.vector unit) (h.vector lengths)
  have keys : Cost (fun i : I => (Format.vec (i.m + z i) (.addr ((N i).scheme.m + z i))).width) :=
    ((Long.row (addr (h.address.add hz.long.of_exp))).expand hz.block).mono fun _ => (Format.width_vec ..).le
  have cols := pack (pack (pack ll lr) keys) (pack (parent.vector records) (h.vector records))
  refine (work.add (grid.add (cols.scale 34))).mono fun i => ?_
  rw [SpanPlan.emitCost, pow_add]

include h hj hp hz in
private theorem prep : Cost (fun i : I => i.A.carryPrep (N i) (j i) (z i) i.payload (p i)) := by
  have input := pack (h.requests hj hp) (h.attached (h.transport hj))
  have act := h.cost (h.layer (Short.block ((short_const 1).add (h.carryWidth hj hz))))
  have size := ((short_const 110).add ((short_const 4).mul ((hz.of_exp.add (h.rowLog hj)).add loadsShort))).pow 200
  have rows := (h.rowCount hj).mul (Short.block size)
  have data := (h.cost rows).add (Row.hosts (rows.left hz.block))
  refine (((((input.add act).add data).add (h.emit hj hz)).scale 1000)).mono fun i => ?_
  unfold Attachment.carryPrep
  simp only [add_mul, mul_assoc]
  rfl

include h in
private theorem volume : Total (fun i : I => Attachment.volume i.x i.y (N i).scheme.m) := by
  simpa only [Attachment.volume, add_assoc, mul_one] using
    (h.cost (long_const 1).row).total.add (outer_const 1).total

include h hj hp hz in
theorem carryCost : Total (fun i : I =>
    i.A.carryCost (N i) (j i) (p i) (z i) i.x i.y i.payload i.p) := by
  obtain ⟨K, hK⟩ := Prices.shipment_le
  have small : Outer (fun i : I => 1000 + i.p.W + i.payload + i.payload) :=
    (((outer_const 1000).add price).add loads).add loads
  have medium := ((small.block.add hz.block.of_exp).add (loads.block.add (block_const 1))).add (h.rowLog hj).block
  have big := ((((Block.long medium).add hosts).add h.address).add world).add power
  have row := (Long.row (big.pow K)).add ((h.rowCount hj).mul (medium.pow K))
  have work := h.bothHosts (row.left hz.block)
  have traffic := (parent.volume.add h.volume).mul (small.pow K)
  have costs := (Cost.total (((h.attached (h.transport hj)).scale 4).add work)).add traffic
  refine ((h.prep hj hp hz).total.add costs).mono fun i => ?_
  unfold Attachment.carryCost
  apply Nat.add_le_add_left
  simpa only [mul_assoc] using hK i.F i.p (i.A.transport (N i) (j i)).format.width
    i.m (Attachment.volume i.x i.y i.m) i.payload
    (N i).scheme.m (Attachment.volume i.x i.y (N i).scheme.m) i.payload
    (z i) (i.payload + 1) (i.A.carryRows (N i) (j i))

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Case.Child
end

/-! # The common state space after local concentration -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire}
    (D : Template F) (s : Plan) (T : ℕ) (L : ℝ) (z payload : ℕ)

structure Publication where
  R : ℕ
  g : ℕ
  P : Rounds.Input F x y D.scheme.h s.D T R g (10000 * L)
  Q : LocalTerm F x y D.scheme.h (s.b * z)
  ready : Concentrated P Q s.C s.d 10
  live : Nonempty Q.V
  r : D.format.obj
  showing : D.Shows r Q
  fits : D.scheme.Fits r.1 (2 ^ D.scheme.m + wd x + wd y) payload

abbrev publicEncoding :
    Encoding (fun i : Publication (x := x) (y := y) D s T L z payload => i.Q.diagram) where
  scheme := D.scheme
  volume := 2 ^ D.scheme.m + wd x + wd y
  height := payload
  extra := .vec D.scheme.m D.header
  rows i := i.r.1
  data i := i.r.2
  presents i := i.showing.pres
  fits i := i.fits

abbrev publication : Snapshot.{1} F x y := (publicEncoding D s T L z payload).snapshot
abbrev border := D.sweep.border (s.b * z) (1 / (s.D : ℝ) ^ 4)

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-! # Resource limits from a published term to the next charged board -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly
variable {F : Type} [Field F] {x y : Wire}

namespace BoundaryScale
variable (D : Template F) (z payload r : ℕ) (p : Prices F)

def base := 100 + 2 ^ r + D.scheme.h + Nat.clog 2 (1 + z) + 2 ^ D.scheme.e + payload + Nat.clog 2 (1 + D.scheme.ℓ + D.count)
def metadata := base D z payload r + D.scheme.ℓ + D.count
def short := metadata D z payload r + p.W
def outer := 100 + p.W + D.scheme.h + payload + D.scheme.e + Nat.clog 2 (1 + z)
def long := 100 + p.w + p.w ^ p.power + short D z payload r p
def cost (K : ℕ) :=
    2 ^ D.scheme.m * (long D z payload r p) ^ K + 2 ^ (D.scheme.m + D.scheme.h) * (short D z payload r p) ^ K +
      (wd x + wd y) * (outer D z payload p) ^ K

end BoundaryScale

structure Requirements (D : Template F) (s : Plan) (T : ℕ) (L : ℝ) (z payload : ℕ) (p : Prices F)
    (r d K : ℕ) : Prop where
  positive : 1 ≤ L
  unit : 0 < z
  lower : (s.b * z) * s.D ^ s.c ≤ T
  upper : T ≤ z * s.M
  height : s.n * r ≤ D.scheme.h
  room : s.K ≤ 2 ^ r
  slack : (s.K : ℝ) * T * (2 ^ (D.scheme.m + D.scheme.h) : ℕ) ≤ L * (2 : ℝ) ^ r
  degree : D.scheme.d ≤ d
  single : D.scheme.k = 0
  alphabet : Nat.clog 2 (Nat.card F) ≤ 2 ^ r
  small : (BoundaryScale.metadata D z payload r) ^ K ≤ D.scheme.m
  address : 4 * D.scheme.m ≤ p.w

structure Restored (D : Template F) (s : Plan) (T : ℕ) (L : ℝ) (z payload : ℕ) (p : Prices F)
    (r K : ℕ) where
  next : Layer F x y
  ready : next.Ready s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor
  loopless : next.Loopless
  lower : D.scheme.m ≤ next.template.scheme.m
  seats : next.template.scheme.m + next.template.scheme.h ≤ D.scheme.m + D.scheme.h + K
  blocks : next.template.scheme.h + s.n * r = D.scheme.h
  ports : next.template.scheme.e ≤ 5
  degree : next.template.scheme.d = 3
  volume : next.volume = 2 ^ next.template.scheme.m + wd x + wd y
  height : next.height ≤ next.template.scheme.h + s.d + s.p + Nat.clog 2 T
  labels : next.template.scheme.ℓ + next.template.count ≤
    K * (D.scheme.ℓ + D.count) + (BoundaryScale.base D z payload r) ^ K
  keys : Finset (Table F)
  few : keys.card ≤ (BoundaryScale.short D z payload r p) ^ K
  transfer : Transforms F ((BoundaryScale.short D z payload r p) ^ K) keys
    (publication D s T L z payload) next.snapshot (BoundaryScale.cost (x := x) (y := y) D z payload r p K)

def Restarts (k : Type) [Field k] (s : Plan) (d K : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra k F] {x y : Wire} (D : Template F)
    (T : ℕ) (L : ℝ) (z payload : ℕ) (p : Prices F) (r : ℕ),
    Requirements D s T L z payload p r d K → Nonempty (Restored (x := x) (y := y) D s T L z payload p r K)

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-! # Metadata lengths immediately after cutting off the border -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly Coloring

variable {F : Type} [Field F] (D : Template F) (s : Plan) (z payload r : ℕ)

theorem width_bits {s : Plan} {T z : ℕ} (h : T ≤ z * s.M) : Nat.clog 2 T ≤ Nat.clog 2 (1 + z) + s.M := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul ((Nat.le_add_left ..).trans (Nat.le_pow_clog (by decide) _))
    Nat.lt_two_pow_self.le)

abbrev inside := D.sweep.cut (s.b * z) (1 / (s.D : ℝ) ^ 4)

theorem cut_length :
    (inside D s z).scheme.ℓ = D.scheme.ℓ + 1 + 2 ^ D.scheme.d ∧
    (border D s z).ℓ = D.scheme.ℓ + 1 + 2 ^ D.scheme.d + D.count ∧
    (inside D s z).count = 1 + D.count := by
  refine ⟨D.sweep.scheme.cut_length, D.sweep.border_length .., ?_⟩
  change (Format.pair .bit (.addr D.count)).width = _
  rw [Format.width_pair, Format.width_bit, Format.width_addr]

namespace BoundaryScale

omit [Field F] in
theorem base_lower : 100 + 2 ^ r + D.scheme.h + Nat.clog 2 (1 + z) + 2 ^ D.scheme.e + payload ≤ base D z payload r :=
  Nat.le_add_right ..

omit [Field F] in
theorem two : 2 ≤ base D z payload r := by
  have := base_lower D z payload r
  have := Nat.zero_le (2 ^ r)
  have := Nat.zero_le (2 ^ D.scheme.e)
  omega

omit [Field F] in
theorem lower : base D z payload r ≤ metadata D z payload r := by unfold metadata; omega

private theorem logarithm (a b c : ℕ) :
    Nat.clog 2 (1 + (a + 1 + 2 ^ b) + (a + 1 + 2 ^ b + c)) ≤ Nat.clog 2 (1 + a + c) + b + 3 := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  have h := Nat.le_pow_clog (by decide : 1 < 2) (1 + a + c)
  have h₁ := Nat.le_mul_of_pos_right (2 ^ Nat.clog 2 (1 + a + c)) (Nat.two_pow_pos b)
  have h₂ := Nat.le_mul_of_pos_left (2 ^ b) (Nat.two_pow_pos (Nat.clog 2 (1 + a + c)))
  rw [pow_add, pow_add]
  omega

variable {d : ℕ} (hd : D.scheme.d ≤ d)
include hd

theorem cut_base : Contraction.base (border D s z) r z payload ≤ 3 * base D z payload r + d := by
  obtain ⟨h₁, h₂, _⟩ := cut_length D s z
  change 100 + 2 ^ r + D.scheme.h + Nat.clog 2 (1 + z) + 2 + 2 ^ D.scheme.e + 2 ^ D.scheme.e + payload+
    Nat.clog 2 (1 + (inside D s z).scheme.ℓ + (border D s z).ℓ) ≤ _
  rw [h₁, h₂]
  have h := logarithm D.scheme.ℓ D.scheme.d D.count
  have := Nat.zero_le (2 ^ r)
  have := Nat.zero_le (2 ^ D.scheme.e)
  unfold base
  omega

theorem cut_short : Contraction.short (border D s z) r z payload ≤
    4 * metadata D z payload r + (4 + d + 2 * 2 ^ d) := by
  have h := cut_base D s z payload r hd
  have hg := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  change Contraction.base (border D s z) r z payload + (inside D s z).scheme.ℓ +
    (border D s z).ℓ + (inside D s z).count ≤ _
  obtain ⟨h₁, h₂, h₃⟩ := cut_length D s z
  rw [h₁, h₂, h₃]
  unfold metadata
  omega

end BoundaryScale

variable {D s z payload r} {T d K K' : ℕ} {L : ℝ} {p : Prices F}

theorem Requirements.shrink (h : Requirements D s T L z payload p r d K) (hk : K' ≤ K) :
    Requirements D s T L z payload p r d K' :=
  { h with small := (Nat.pow_le_pow_right
      ((show 0 < 2 by decide).trans_le ((BoundaryScale.two ..).trans (BoundaryScale.lower ..))) hk).trans h.small }

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-! # Capacity required to pass from a printed diagram to the core -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly
variable {F : Type} [Field F] {x y : Wire} {D : Template F} {s : Plan} {p : Prices F}
  {r d z payload T H K : ℕ} {L : ℝ}

namespace BoundaryScale

theorem linear {N : ℕ} (hn : 2 ≤ N) (a b : ℕ) : a * N + b ≤ N ^ (a + b + 1) := by
  have hf := Nat.lt_two_pow_self (n := a + b)
  have hb := Nat.le_mul_of_pos_right b (show 0 < N by omega)
  calc
    _ ≤ (a + b) * N := by rw [add_mul]; omega
    _ ≤ N ^ (a + b) * N := Nat.mul_le_mul_right _ (hf.le.trans (Nat.pow_le_pow_left hn _))
    _ = _ := (pow_succ ..).symm

def charge (d : ℕ) := 4 + (4 + d + 2 * 2 ^ d) + 1

theorem coded (hd : D.scheme.d ≤ d) :
    Contraction.short (border D s z) r z payload ≤ (metadata D z payload r) ^ (charge d) :=
  (cut_short D s z payload r hd).trans (linear ((two ..).trans (lower ..)) _ _)

theorem origin (hd : D.scheme.d ≤ d) :
    Contraction.base (border D s z) r z payload ≤ (base D z payload r) ^ (3 + d + 1) :=
  (cut_base D s z payload r hd).trans (linear (two ..) _ _)

theorem increasing (hj : H ≤ K) : cost (x := x) (y := y) D z payload r p H ≤
    cost (x := x) (y := y) D z payload r p K := by
  have hm := (two D z payload r).trans (lower ..)
  have hS : 0 < short D z payload r p := by unfold short; omega
  have hO : 0 < outer D z payload p := by unfold outer; omega
  have hL : 0 < long D z payload r p := by unfold long; positivity
  unfold cost
  gcongr

theorem plus : cost (x := x) (y := y) D z payload r p H + cost (x := x) (y := y) D z payload r p K ≤
    cost (x := x) (y := y) D z payload r p (max H K + 1) := by
  have hm := (two D z payload r).trans (lower ..)
  have hs : 2 ≤ short D z payload r p := by unfold short; omega
  have ho : 2 ≤ outer D z payload p := by unfold outer; omega
  have hl : 2 ≤ long D z payload r p := hs.trans (Nat.le_add_left ..)
  unfold cost
  rw [add_add_add_comm, add_add_add_comm (2 ^ D.scheme.m * _ ^ H), ← mul_add, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (BatchDescent.Phase.Poly.pow_sum hl ..))
    (Nat.mul_le_mul_left _ (BatchDescent.Phase.Poly.pow_sum hs ..)))
    (Nat.mul_le_mul_left _ (BatchDescent.Phase.Poly.pow_sum ho ..))

end BoundaryScale

theorem Requirements.pass (h : Requirements D s T L z payload p r d K)
    (hk : BoundaryScale.charge d * H + 5 ≤ K) :
    4 * D.scheme.h ≤ D.scheme.m ∧ (short (border D s z) r z payload) ^ H ≤ D.scheme.m ∧
      2 * (D.scheme.m + s.n * r + s.K) ≤ p.w := by
  let a := BoundaryScale.metadata D z payload r
  have hm : 2 ≤ a := (BoundaryScale.two ..).trans (BoundaryScale.lower ..)
  have hb := (BoundaryScale.base_lower D z payload r).trans (BoundaryScale.lower ..)
  have hx : 4 * a ≤ D.scheme.m := calc
    _ ≤ a ^ 5 := BoundaryScale.linear hm 4 0
    _ ≤ a ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := h.small
  have height := h.height
  have room := h.room
  have address := h.address
  have := Nat.zero_le (2 ^ D.scheme.e)
  have := Nat.zero_le (2 ^ r)
  refine ⟨by omega, ?_, by omega⟩
  calc
    _ ≤ (a ^ BoundaryScale.charge d) ^ H := Nat.pow_le_pow_left (BoundaryScale.coded h.degree) H
    _ ≤ a ^ K := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := h.small

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-! # Withdrawing arity-zero factors from a concentrated term -/

noncomputable section
namespace Unification.OmegaNetworks.Compression
open Assembly Packing Rounds

variable {F : Type} [Field F] {x y : Wire} {h u : ℕ}

abbrev Rounds.LocalTerm.sweep (Q : LocalTerm F x y h u) : LocalTerm F x y h u :=
  { Q with diagram := Q.diagram.sweep
           freeze := ⟨Q.freeze.frozen, Q.freeze.exterior, Q.freeze.separate⟩
           frame := ⟨Q.frame.place, Q.frame.frozen, Q.frame.keep, Q.frame.N, Q.frame.C, Q.frame.ns,
             Q.frame.cs, Q.frame.sub, Q.frame.group, Q.frame.edge, Q.frame.full⟩ }

namespace Assembly.Template.Shows
variable {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u} (p : D.Shows r Q)

def sweep : D.sweep.Shows r Q.sweep where
  pres := p.pres.sweep
  host := p.host
  vertex := p.vertex
  directed t := by
    change D.scheme.direction r.1 (p.pres.sweepSeats.ends t).1 = _
    rw [p.pres.sweep_end]; exact p.directed t
  uniform t := by
    change D.scheme.width r.1 (p.pres.sweepSeats.ends (.inl (.inr t))).1 = _
    rw [p.pres.sweep_end]; exact p.uniform t
  index := p.index
  neighbor := p.neighbor
  live := p.live
  frozen := p.frozen
  closed := p.closed
  reciprocal := p.reciprocal
  edge := p.edge
  core := p.core
  charge := p.charge
  amount := p.amount

end Assembly.Template.Shows

namespace Rounds.Contraction.Publication
variable {D : Template F} {s : Plan} {T z payload : ℕ} {L : ℝ}
  (X : Publication (x := x) (y := y) D s T L z payload)

def sweep : Publication (x := x) (y := y) D.sweep s T L z payload where
  R := X.R
  g := X.g
  P := X.P
  Q := X.Q.sweep
  ready := ⟨X.ready.cells, X.ready.coreDegree, X.ready.fullDegree, X.ready.frozenCount,
    X.ready.frozenMax, X.ready.frozenSquare, X.ready.coreMax, X.ready.coreSum⟩
  live := X.live
  r := X.r
  showing := X.showing.sweep
  fits := X.fits

def Neutral : Prop :=
  ∀ v, X.Q.diagram.arity v = 0 → ∀ t, Transcript.sample (X.Q.diagram.table v) t = 1

theorem neutral : X.sweep.Neutral := X.Q.diagram.sweep_neutral

end Rounds.Contraction.Publication
end Unification.OmegaNetworks.Compression
end

/-! # Admission of a neutralized concentrated diagram -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Publication
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {s : Plan} {T z payload : ℕ} {L : ℝ}
  (X : Publication (x := x) (y := y) D s T L z payload) (h : D.scheme.k = 0)
  (hs : s.Fits) (hz : 0 < s.b * z) (hL : 1 ≤ L) (hT : 0 < T)

local notation "u" => s.b * z
local notation "A" => D.border u (1 / (s.D : ℝ) ^ 4)
local notation "Z" => frozen hs L X.Q

abbrev packet := X.showing.encloses h hz Z rfl rfl

abbrev entry : Attachment.Data (A) x y u :=
  incoming hs L X.Q hz X.showing.packets (X.packet h hs hz)

include hL hT in
theorem ready_entry (hn : X.Neutral) :
    Ready (A) (fringe s T L) z s.c (s.D ^ s.c) (origin s T L) (X.entry h hs hz) := by
  refine incoming_ready hs (X.packet h hs hz) X.ready hL hT X.live (fun i => hn i.val) ?_ ?_
  · intro j
    exact (X.showing.span hz Z rfl rfl j).ge
  · intro i
    exact ⟨_, (X.showing.charge i.val).trans (Nat.cast_add ..).symm⟩

theorem fit_entry : (X.entry h hs hz).Fits payload := (X.showing.retag h Z).fits X.fits

theorem eval_entry : (X.entry h hs hz).diagram.eval = X.Q.diagram.eval :=
  funext fun i => funext fun j => X.Q.freeze.reconstruct i j

theorem store_entry (i : Val x) (j : Val y) :
    (X.entry h hs hz).data (X.fit_entry h hs hz) i j = D.scheme.store X.r.1 X.fits (X.showing.pres.exterior i j) :=
  eq_of_heq ((X.showing.retag h Z).store X.fits i j)

def out : (initial (x := x) (y := y) (border D s z) s T L z payload).state :=
  ⟨X.sweep.entry h hs hz, X.sweep.ready_entry h hs hz hL hT X.neutral, X.sweep.fit_entry h hs hz⟩

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Publication
end

/-! # Converting concentrated terms into attached cores -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (D : Template F) (s : Plan) (z payload : ℕ)

abbrev entryLabel := weightTable (A := .addr D.scheme.ℓ) (D := .addr D.scheme.ℓ) id D.scheme.scalar

theorem entryLabel_arity : Processor.arity (entryLabel D) = 2 * D.scheme.ℓ := by
  simp only [entryLabel, weightTable, Processor.arity, lookup, wd_word, Format.width_addr, two_mul]

def entryCost (x y : Wire) : ℕ :=
  let width := (Attachment.payload x y payload D.scheme.m).width
  updateCost D.scheme.m D.scheme.d D.scheme.h (.addr D.scheme.ℓ) (.addr D.scheme.ℓ) +
    4 * (Format.vec D.scheme.m D.header).width + 4 * width +
    (D.sweep.encloseCost (s.b * z) (1 / (s.D : ℝ) ^ 4) + 4 * width)

variable {D s z payload} {L : ℝ} {T : ℕ}
local notation "E" => publicEncoding (x := x) (y := y) D s T L z payload
local notation "A" => border D s z

theorem entry_transfer (hs : s.Fits) (hz : 0 < s.b * z) (hL : 1 ≤ L) (hT : 0 < T)
    (h : D.scheme.k = 0) : Transforms F (3 + 2 * D.scheme.ℓ) {entryLabel D}
      (publication (x := x) (y := y) D s T L z payload) (initial A s T L z payload)
      (entryCost D s z payload x y) := by
  let u := 3 + 2 * D.scheme.ℓ
  let G : Set (Table F) := {entryLabel D}
  have hu : 3 ≤ u := Nat.le_add_right ..
  have hE := (E).sweep_stage (L := G) hu (Nat.le_add_left ..) (Set.mem_singleton _)
  let f := D.sweep.enclose (s.b * z) (1 / (s.D : ℝ) ^ 4)
  have build := D.sweep.enclose_net (s.b * z) (1 / (s.D : ℝ) ^ 4) (L := G) hu
  have keep := Map.circuit (L := G) hu (Circuit.id F (E).payload)
  have net := build.par keep
  let out := fun i : Publication (x := x) (y := y) D s T L z payload => i.out h hs hz hL hT
  have after := Transforms.of_map (X := (E).sweep.snapshot) (Y := initial A s T L z payload)
    (Prod.map f id) out net
    (fun i => (Publication.eval_entry (Publication.sweep i) h hs hz).symm)
    (fun i a b => Prod.ext rfl (Publication.store_entry (Publication.sweep i) h hs hz a b).symm)
  exact hE.comp after

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-! # Host, cell, and exterior-bit charges of the input stage -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly Coloring

private theorem budget14 {n : ℕ} (hn : 100 ≤ n) :
    4 * n ^ 2 + 24 * n + 24 + n ^ 13 ≤ n ^ 14 := by
  have h₁ : n ≤ n ^ 13 := Nat.le_self_pow (by decide) n
  have h₂ : n ^ 2 ≤ n ^ 13 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ n ^ 13 * 100 := by omega
    _ ≤ n ^ 13 * n := Nat.mul_le_mul_left _ hn
    _ = _ := (pow_succ ..).symm

variable {F : Type} [Field F] (D : Template F) (s : Plan) (z payload : ℕ) (x y : Wire)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h
local notation "p" => (2 ^ D.scheme.d)
local notation "ℓ" => D.scheme.ℓ

theorem entry_cost :
    let short := 10000 + p + ℓ + D.count + payload
    entryCost D s z payload x y ≤ 2 ^ m * (short + m) ^ 14 + 2 ^ (m + h) * short ^ 14 +
      (wd x + wd y) * (100 + payload) ^ 14 := by
  intro short
  let t := short + m
  have hshort : 10000 + p + ℓ + D.count ≤ short := Nat.le_add_right ..
  have hp : p ≤ short := by unfold short; omega
  have hmin : 10000 ≤ short := by unfold short; generalize p = n; omega
  have hlong : short ≤ t := Nat.le_add_right ..
  have hw : payload ≤ short := Nat.le_add_left ..
  have hm : m ≤ t := Nat.le_add_left ..
  have hcost : D.sweep.encloseCost (s.b * z) (1 / (s.D : ℝ) ^ 4) ≤ 2 ^ m * t ^ 13 + 2 ^ (m + h) * short ^ 2 :=
    D.sweep.enclose_bound _ _ hshort
  have hh : (Format.vec D.scheme.m D.header).width = 2 ^ m * (2 + p * 2 + 2 ^ h * D.count) := by
    simp only [Template.header, Group.Flags, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [Format.width_bit]
    ring
  have hwidth : (Attachment.payload x y payload m).width ≤ (payload + 1) * (2 * (2 ^ m + wd x + wd y)) :=
    Fmt.width_payload ..
  have main : 4 * (p * m) + 8 * p + 16 * payload + 24 + t ^ 13 ≤ t ^ 14 := by
    have hu : p * m ≤ t ^ 2 := (Nat.mul_le_mul (hp.trans hlong) hm).trans_eq (pow_two t).symm
    have hb := budget14 (show 100 ≤ t by omega)
    omega
  have cell : 1 + 2 * ℓ + 4 * D.count + short ^ 2 ≤ short ^ 14 := by
    have hb := budget14 (show 100 ≤ short by omega)
    generalize p = n at hshort
    omega
  have bit : 16 * (payload + 1) ≤ (100 + payload) ^ 14 := by
    have hb := budget14 (show 100 ≤ 100 + payload by omega)
    omega
  unfold entryCost updateCost
  dsimp only
  rw [hh, Format.width_addr]
  calc
    _ ≤ 2 ^ m * (4 * (p * m) + 2 ^ h * (1 + ℓ + ℓ)) + 4 * (2 ^ m * (2 + p * 2 + 2 ^ h * D.count))
        + 4 * ((payload + 1) * (2 * (2 ^ m + wd x + wd y))) +
        (2 ^ m * t ^ 13 + 2 ^ (m + h) * short ^ 2 + 4 * ((payload + 1) * (2 * (2 ^ m + wd x + wd y)))) := by
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hwidth) _)
        (Nat.add_le_add hcost (Nat.mul_le_mul_left _ hwidth))
    _ = 2 ^ m * (4 * (p * m) + 8 * p + 16 * payload + 24 + t ^ 13) +
        2 ^ (m + h) * (1 + 2 * ℓ + 4 * D.count + short ^ 2) + (wd x + wd y) * (16 * (payload + 1)) := by
      rw [pow_add]
      generalize t ^ 13 = T, short ^ 2 = S
      ring
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ main)
      (Nat.mul_le_mul_left _ cell)) (Nat.mul_le_mul_left _ bit)

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-! # Restoring the frozen border after the final contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Recovery
open Assembly Contraction

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
    {A : Attachment D} {s : Plan} {T : ℕ} {L : ℝ} {z k : ℕ}
    (hs : s.Fits) (hz : 0 < z) (ht : T ≤ z * s.M)
local notation "I" => Snapshot.state (final (x := x) (y := y) A s T L z k)

include hs hz ht in
theorem feasible (i : I) : Restore.Feasible i.val s.full s.slots s.slots :=
  ⟨allocation hs hz ht i, i.property.1.bounded.1, i.property.1.simple le_rfl⟩

abbrev data (i : I) := (feasible hs hz ht i).data

theorem board_ready (hL : 0 ≤ L) (i : I) :
    (data hs hz ht i).board.Ready 5 s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor := by
  have h := i.property.1
  have lo (t : i.val.T) : (z : ℝ) ≤ i.val.L.charge t := by
    obtain ⟨n, hn, he⟩ := h.charge t
    rw [he]; exact Nat.cast_le.mpr hn
  exact Restore.Data.ready (data hs hz ht i) hs hL ht h.test.cover
    (fun j => Nat.cast_le.mpr (h.parallel j)) lo h.bounded h.width h.total h.test.square h.test.maximum

def height (s : Plan) (T : ℕ) := s.d + s.p + Nat.clog 2 T

theorem arity (hL : 0 ≤ L) (i : I) (v : (data hs hz ht i).board.diagram.V) :
    (data hs hz ht i).board.diagram.arity v ≤ 2 ^ (height s T) := by
  let P := (data hs hz ht i).board
  have hc := (P.cover v).trans ((board_ready hs hz ht hL i).2.2.2 v).1
  have hu : (P.diagram.arity v : ℝ) ≤ (s.D : ℝ) * (2 ^ s.p * T : ℕ) :=
    hc.trans (div_le_self (by positivity) (by norm_num))
  have hu' : P.diagram.arity v ≤ s.D * (2 ^ s.p * T) := by exact_mod_cast hu
  refine hu'.trans ?_
  rw [height, pow_add, pow_add, mul_assoc, Plan.D]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))

variable (x y A k) (hL : 0 ≤ L)
abbrev raw := Restore.rawLayer (fun i : I => data hs hz ht i) (height s T) (arity hs hz ht hL)
abbrev layer := Restore.layer (fun i : I => data hs hz ht i) (height s T) (arity hs hz ht hL)

theorem ready :
    (layer x y A k hs hz ht hL).Ready s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor ∧
    (layer x y A k hs hz ht hL).Loopless :=
  Restore.ready _ _ _ (board_ready hs hz ht hL)

end Unification.OmegaNetworks.Compression.Rounds.Recovery
end

/-! # Fixed port count at a round boundary -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Recovery
open Assembly Contraction

section
variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (s : Plan) (T k : ℕ) (W : Prices F)

abbrev measure : Restore.Measure where
  F := F
  D := D
  A := A
  N := s.full
  r := s.slots
  s := s.slots
  c := W
  w := max k (D.scheme.h + height s T) + 1
  fst := k
  snd := height s T

end
variable {F : Type} [Field F] {D : Template F} (x y : Wire) (A : Attachment D) (k : ℕ)
  {s : Plan} {T : ℕ} {L : ℝ} {z : ℕ}
  (hs : s.Fits) (hz : 0 < z) (ht : T ≤ z * s.M) (hL : 0 ≤ L)
local notation "Y" => layer x y A k hs hz ht hL

abbrev restored : Layer F x y :=
  Merge.layer (layer x y A k hs hz ht hL) (ready x y A k hs hz ht hL).2 rfl

theorem stable :
    (restored x y A k hs hz ht hL).Ready s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor ∧
    (restored x y A k hs hz ht hL).Loopless :=
  ⟨Merge.ready Y _ _ (ready x y A k hs hz ht hL).1, Merge.loopless Y _ _⟩

end Unification.OmegaNetworks.Compression.Rounds.Recovery
end

/-! # A uniform budget for restoration, scalar withdrawal and span merging -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Recovery
open Assembly Contraction BatchDescent.Phase

/-- One exponent works for all fields and legal input layers. The sum
of the four gate sizes bounds the largest gate arity. -/
theorem estimate : ∃ K : ℕ, ∀ {F : Type} [Field F] {D : Template F}
    (x y : Wire) (A : Attachment D) (k : ℕ) {s : Plan} {T : ℕ} {L : ℝ} {z : ℕ}
    (hs : s.Fits) (hz : 0 < z) (ht : T ≤ z * s.M) (hL : 0 ≤ L) (W : Prices F),
    let i := measure A s T k W
    let P := raw x y A k hs hz ht hL
    let Q := layer x y A k hs hz ht hL
    Restore.gateWidth A i.N i.r i.s + Restore.commandSize A i.N i.r i.s i.w +
        2 * (Restore.script A.scheme).width +
        SpanProgram.size Q.template.scheme 0 (Q.height + 1) (Merge.dim Q.template.scheme) ≤ i.short ^ K ∧
    Restore.stageCost A i.N i.r i.s z i.w x y i.fst i.snd W +
      P.encoding.sweepCost + Merge.layerCost Q W ≤ i.budget x y K := by
  obtain ⟨f, hf⟩ := Restore.Measure.bound
  obtain ⟨g, hg⟩ := Restore.Measure.sweep_bound
  obtain ⟨h, hh⟩ := Merge.price
  refine ⟨max (max f g + 1) h + 1, ?_⟩
  intro F _ D x y A k s T L z hs hz ht hL W i P Q
  obtain ⟨gate, stage⟩ := hf i z x y
  have sweep := (i.sweep_estimate x y z P rfl rfl rfl).trans (hg i x y)
  obtain ⟨merge, hcost⟩ := hh i Q z rfl rfl rfl
  constructor
  · have ht : i.short ^ f ≤ i.short ^ (max f g + 1) :=
      Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) i.short_two) (by omega)
    exact (Nat.add_le_add (gate.trans ht) merge).trans (Poly.pow_sum i.short_two ..)
  · have hj := (Nat.add_le_add stage sweep).trans (i.add x y f g)
    exact (Nat.add_le_add hj hcost).trans (i.add x y _ h)

end Unification.OmegaNetworks.Compression.Rounds.Recovery
end

/-!
# Reassembling one complete round

Choose four shared dictionary entries before fixing the admissible
set of tables. The output has one station at each occurrence and
a fixed, degree-independent number of port indices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Recovery
open Assembly Contraction
open scoped Classical

private theorem more {a b m l : ℕ} :
    (b + 1) * (2 ^ (m + l) + 2 ^ (m + l)) ≤ 2 ^ l * ((max a b + 1) * (2 ^ m + 2 ^ (m + l))) := by
  rw [mul_left_comm (2 ^ l), mul_add (2 ^ l), pow_add]
  apply Nat.mul_le_mul (Nat.succ_le_succ (le_max_right a b))
  exact Nat.add_le_add (mul_comm ..).le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos l))

theorem run : ∃ K : ℕ, ∀ {F : Type} [Field F] {D : Template F}
    (x y : Wire) (A : Attachment D) (k : ℕ) {s : Plan} {T : ℕ} {L : ℝ} {z : ℕ}
    (hs : s.Fits) (hz : 0 < z) (ht : T ≤ z * s.M) (hL : 0 ≤ L) (W : Prices F),
    let i := measure A s T k W
    1 ≤ i.m → i.m + i.d ≤ W.w →
    2 ^ i.l * ((max i.fst (i.h + i.snd) + 1) * (2 ^ i.m + 2 ^ (i.m + i.l))) < 2 ^ W.w →
    ∃ gates : Finset (Table F), gates.card ≤ 4 ∧
      ∀ {U : ℕ} {C : Set (Table F)}, 3 ≤ U → ↑gates ⊆ C → i.short ^ K ≤ U →
        Transforms F U C (final (x := x) (y := y) A s T L z k)
          (restored x y A k hs hz ht hL).snapshot (i.budget x y K) := by
  obtain ⟨K, hK⟩ := estimate
  refine ⟨K, ?_⟩
  intro F _ D x y A k s T L z hs hz ht hL W i hm hd hc
  let ok := Ready (u := z) A (fringe (x := x) (y := y) s T L) z 3 s.full (destination s T L)
  let P := raw x y A k hs hz ht hL
  let Q := layer x y A k hs hz ht hL
  have hk : k < i.w := Nat.lt_succ_of_le (le_max_left ..)
  have hw : i.h + i.snd < i.w := Nat.lt_succ_of_le (le_max_right ..)
  obtain ⟨a, ha⟩ := Restore.stage ok (feasible hs hz ht) (arity hs hz ht hL) W hm hd hc hk hw
  let b := (Restore.program A i.N i.r i.s i.w).gate
  let c := P.encoding.sweepTable
  let d := (Merge.script Q).gate
  let menu : Finset (Table F) := {a, b, c, d}
  refine ⟨menu, ?_, ?_⟩
  · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_le_three _)
  intro U C hu incl fit
  have ga : a ∈ C := incl (by simp [menu])
  have gb : b ∈ C := incl (by simp [menu])
  have gc : c ∈ C := incl (by simp [menu])
  have gd : d ∈ C := incl (by simp [menu])
  obtain ⟨hf, he⟩ := hK x y A k hs hz ht hL W
  have widths := hf.trans fit
  obtain ⟨h₁, h₂, h₃, h₄⟩ :
      Restore.gateWidth A i.N i.r i.s ≤ U ∧ Restore.commandSize A i.N i.r i.s i.w ≤ U ∧
        2 * (Restore.script A.scheme).width ≤ U ∧
        SpanProgram.size Q.template.scheme 0 (Q.height + 1) (Merge.dim Q.template.scheme) ≤ U := by
    refine ⟨?_, ?_, ?_, (Nat.le_add_left ..).trans widths⟩
    · exact ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))).trans widths
    · exact ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))).trans widths
    · exact ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans widths
  have recode := ha hu ga gb h₁ h₂
  have clean := Restore.withdraw (fun j => data hs hz ht j) (height s T) (arity hs hz ht hL) hu h₃ gc
  have join := Merge.transforms Q (ready x y A k hs hz ht hL).2 rfl W hu h₄ gd
    (hm.trans (Nat.le_add_right ..)) (more.trans_lt hc)
  exact ((recode.comp clean).comp join).mono he

end Unification.OmegaNetworks.Compression.Rounds.Recovery
end
