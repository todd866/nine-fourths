-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardExterior

/-!
# Pairing the two contacts of a terminal wire

One extra bit distinguishes self from a numbered neighbor.
Positions naming their own host, including unused positions,
are fixed individually.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring
open scoped Classical

def hop {d : ℕ} : Option (B d) ↪ B (d + 1) :=
  (⟨fun i => i.elim (0, 0) (fun j => (j, 1)), by
    rintro (_|i) (_|j) h
    · rfl
    · exact ((by decide : (0 : B 1) ≠ 1) (congrArg Prod.snd h)).elim
    · exact ((by decide : (1 : B 1) ≠ 0) (congrArg Prod.snd h)).elim
    · exact congrArg some (Prod.mk.inj h).1⟩ : Option (B d) ↪ B d × B 1).trans
      (Match.rowIndex d 1).symm.toEmbedding

def reverseHop (d : ℕ) (p : B d → Bool) : B (d + 1) :=
  (Format.addr (d + 1)).code.symm fun i =>
    decide (∃ j, p j = true ∧ (Format.addr (d + 1)).code (hop (some j)) i = true)

private theorem reverse_of_unique {d : ℕ} {p : B d → Bool} (j : B d)
    (h : ∀ k, p k = true ↔ k = j) : reverseHop d p = hop (some j) := by
  unfold reverseHop
  apply (Format.addr (d + 1)).code.symm_apply_eq.mpr
  funext i
  simp [h]

variable {F : Type} (S : Scheme F) (r : S.format.obj)
local notation "idx" => Match.rowIndex S.m (S.d + 1)

abbrev Flags := Format.vec S.m (.vec S.d .bit)
def flags : (Flags S).obj := fun i j => decide ((r i).1 j = i)
abbrev contact (v : B S.m) (i : Option (B S.d)) := (idx).symm (v, hop i)

def extended (v : B S.m) (i : B (S.d + 1)) :=
  let j := Match.rowIndex S.d 1 i
  if j.2 = 1 then (r v).1 j.1 else v

theorem extended_self (v : B S.m) : extended S r v (hop none) = v := by
  change extended S r v ((Match.rowIndex _ _).symm (0, 0)) = v
  simp [extended]

theorem extended_peer (v : B S.m) (j : B S.d) : extended S r v (hop (some j)) = (r v).1 j := by
  change extended S r v ((Match.rowIndex _ _).symm (j, 1)) = _
  simp only [extended, Equiv.apply_symm_apply, ite_true]

def perm (i : B (S.m + (S.d + 1))) :=
  let x := idx i
  let y := extended S r x.1 x.2
  (idx).symm (y, if y = x.1 then x.2 else reverseHop S.d (fun j => decide ((r y).1 j = x.1)))

theorem perm_self (v : B S.m) : perm S r (contact S v none) = contact S v none := by
  simp only [perm, contact, Equiv.apply_symm_apply, extended_self, ite_true]

variable (hr : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r)
include hr

theorem perm_link (v w : B S.m) (i j : B S.d) (h : v ≠ w) (hv : (r v).1 i = w) (hw : (r w).1 j = v) :
    perm S r (contact S v (some i)) = contact S w (some j) := by
  have he := hr v i (hv.trans_ne h.symm)
  rw [hv] at he
  have eq : reverseHop S.d (fun l => decide ((r w).1 l = v)) = hop (some j) := by
    apply reverse_of_unique
    intro k
    rw [decide_eq_true_eq]
    exact ⟨fun h => he.unique h hw, fun h => h ▸ hw⟩
  simp only [perm, contact, Equiv.apply_symm_apply, extended_peer, hv, ite_eq_right h.symm, eq]

theorem perm_involutive : Function.Involutive (perm S r) := by
  intro i
  obtain ⟨⟨v, j⟩, rfl⟩ := (idx).symm.surjective i
  by_cases he : extended S r v j = v
  · have hh : perm S r ((idx).symm (v, j)) = (idx).symm (v, j) := by
      simp only [perm, Equiv.apply_symm_apply, he, ite_true]
    rw [hh, hh]
  let a := Match.rowIndex S.d 1 j
  have ht : a.2 = 1 := by
    by_contra hn
    exact he (ite_eq_right hn)
  have hj : j = hop (some a.1) := (Match.rowIndex S.d 1).eq_symm_apply.mpr (Prod.ext rfl ht)
  rw [hj, extended_peer] at he
  obtain ⟨k, hk, _⟩ := hr v a.1 he
  rw [hj]
  change perm S r (perm S r (contact S v (some a.1))) = _
  rw [perm_link S r hr _ _ _ k (Ne.symm he) rfl hk, perm_link S r hr _ _ _ _ he hk rfl]

end Unification.OmegaNetworks.Assembly.Terminal
end

/-! # A reverse address from simultaneous neighbor flags -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring Install
open scoped Classical

private theorem any_net (F : Type) [Field F] (d : ℕ) :
    Circuit F (.vec d .bit) .bit (fun x => decide (∃ i, x i = true)) (2 * 2 ^ d + 1) := by
  have h := (BNet.any F (B d)).rename (Equiv.prodUnique (B d) Unit).symm (.refl _)
  rw [Fintype.card_fin] at h
  unfold Circuit
  convert h using 1
  funext x u
  change decide (∃ i, x (i, ()) = true) = _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, decide_eq_true_eq]
  rfl

theorem reverseNet (F : Type) [Field F] (d : ℕ) :
    Circuit F (.vec d .bit) (.addr (d + 1)) (reverseHop d) (100 * (2 ^ d) ^ 2) := by
  let X := Format.vec d .bit
  let Y := Format.vec d X
  let A := Format.addr (d + 1)
  have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  let e : A.pins ↪ B d := (Fintype.equivFin A.pins).toEmbedding.trans
    (Fin.castLEEmb ((Format.width_addr _).le.trans hd))
  let mask (i j : B d) := Function.extend e (A.code (hop (some j))) (fun _ => false) i
  let send (x : X.obj) : Y.obj := fun i j => x j && mask i j
  let take (x : X.obj) : A.obj := A.code.symm (fun i => x (e i))
  have hs : Depends (Y.code ∘ send ∘ X.code.symm) 1 := by
    rintro ⟨i, j, t⟩
    exact ⟨{(j, ())}, by simp, fun _ _ h => congrArg (· && mask i j) (h (j, ()) (by simp))⟩
  have hr : Circuit F X A take (X.width + 2 * A.width) :=
    Circuit.project (fun i => (e i, ())) (fun x i => congrFun (A.code.apply_symm_apply _) i)
  let row (x : X.obj) := decide (∃ j, x j = true)
  have ho : Circuit F Y X (fun x i => row (x i)) (2 ^ d * (2 * 2 ^ d + 1)) :=
    Circuit.map _ (fun _ => any_net F d)
  have hm : Circuit F X Y send (X.width + 34 * Y.width) := hs.bnet F
  have eqn : take ∘ (fun x i => row (x i)) ∘ send = reverseHop d := by
    funext x
    apply congrArg A.code.symm
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [row, send, mask, e.injective.extend_apply, A]
  rw [← eqn]
  refine ((hm.comp ho).comp hr).mono ?_
  simp only [X, Y, A, Format.width_vec]
  rw [Format.width_bit, Format.width_addr, mul_one]
  have hp : 1 ≤ 2 ^ d := Nat.two_pow_pos d
  nlinarith

end Unification.OmegaNetworks.Assembly.Terminal
end

/-!
# Testing one proposed transfer

Both banks may contain arbitrary bits. Retain the exact indicator
on all inputs, including malformed local control records.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring Rounds.Contraction
open scoped Classical

variable {F : Type} [Field F] (W : Prices F)
variable {m k k' V V' p w n : ℕ}
local notation "Z" => Fmt.payload m V k
local notation "X" => Fmt.payload m V' k'
local notation "C" => PeerLayout.S m V k m V' k' (2 ^ p)
local notation "U" => Payload.Script m m p w n

def checker (z : ((U).pair Z).obj) (x : (X).obj) : F :=
  (C).kernel F (Payload.Script.decode le_rfl z.1, z.2) x

theorem checker_net {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (hm : 1 ≤ m)
    (ht : 2 ^ p * ((max k k' + 1) * (2 ^ m + 2 ^ m)) < 2 ^ W.w) :
    Kernel F u L ((U).pair Z) X checker (W.shipment (Z).width m V k m V' k' p w n) := by
  let v := (Payload.Script.item w p n).width + W.w ^ W.power
  have hm' : m ≤ W.w := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (((Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))).trans_lt ht)).le
  obtain ⟨a, ha, tag⟩ := W.tag m v hm hm' (Nat.le_add_left ..)
  have decode := Payload.Script.decode_net (L := L) (V := V) (k := k) (V' := V') (k' := k')
    (w := w) (n := n) hu (le_rfl : 2 ^ p ≤ 2 ^ p) tag tag (Nat.le_add_right _ _)
  have kernel : Kernel F u L ((C).control.pair Z) X ((C).kernel F)
      (W.transferCost m V k m V' k' p) := by
    have h := payload_kernel (K := F) (L := L) m V k m V' k' (2 ^ p) hu ht W.tag
    simp only [payloadChannels] at h
    unfold PeerLayout.S PeerLayout.P Prices.transferCost
    exact h
  have go := (decode.par (Map.circuit (L := L) hu (Circuit.id F Z))).then_kernel kernel
  have hb : Payload.Script.cost m k m k' p w v a a ≤
      Payload.Script.cost m k m k' p w v (W.W * (2 ^ m * v)) (W.W * (2 ^ m * v)) := by
    unfold Payload.Script.cost; gcongr
  refine go.mono ?_
  rw [add_comm _ (4 * (Z).width)]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hb _) _) _

end Unification.OmegaNetworks.Assembly.Terminal
end

/-! # Closing the two checks and the station dictionary on a common tape -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring Rounds.Contraction
open scoped Classical

variable {F : Type} [Field F] (S : Scheme F)

abbrev instruction (V t p w n : ℕ) :=
  ((Payload.Script S.m S.m p w n).pair (Payload.Script S.m S.m 0 w n)).pair (Dictionary.headers S V t)

def price (W : Prices F) (S : Scheme F) (V t V' k' p w n : ℕ) :=
  let k := height S t
  let a := (Fmt.payload S.m V k).width
  W.shipment a S.m V k S.m V k p w n + W.shipment a S.m V k S.m V' k' 0 w n +
    Dictionary.price S V t + 64 * ((instruction S V t p w n).width + (Fmt.payload S.m V' k').width + a)

variable (V t V' k' p w n : ℕ)
local notation "J" => instruction S V t p w n
local notation "E" => Fmt.payload S.m V' k'
local notation "Z" => Fmt.payload S.m V (height S t)

def value (x : (J).obj) (y : (E).obj) :=
  ∑ z : Tape S V t, checker (F := F) (x.1.1, z) z * checker (F := F) (x.1.2, z) y *
    Dictionary.weight S V t x.2 z

theorem evaluate (W : Prices F) {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (hm : 1 ≤ S.m)
    (ht : 2 ^ p * ((max (height S t) k' + 1) * (2 ^ S.m + 2 ^ S.m)) < 2 ^ W.w)
    (size : Dictionary.arity S t ≤ u) (label : Dictionary.label S t ∈ L) :
    Kernel F u L ((J).pair E) (.wire .unit)
      (fun z _ => value S V t V' k' p w n z.1 z.2) (price W S V t V' k' p w n) := by
  let k := height S t
  have hc : 2 ^ p * ((max k k + 1) * (2 ^ S.m + 2 ^ S.m)) < 2 ^ W.w := by
    refine lt_of_le_of_lt ?_ ht
    rw [max_self]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (le_max_left ..)))
  have hd : 2 ^ 0 * ((max k k' + 1) * (2 ^ S.m + 2 ^ S.m)) < 2 ^ W.w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.two_pow_pos _)) ht
  have left := checker_net (V := V) (V' := V) (w := w) (n := n) (L := L) W hu hm hc
  have right := checker_net (V := V) (V' := V') (w := w) (n := n) (L := L) W hu hm hd
  have station := Dictionary.realize (V := V) hu size label
  have h := Kernel.contract hu left right station
  unfold price
  dsimp only
  rw [Format.width_pair, Format.width_pair]
  exact h

end Unification.OmegaNetworks.Assembly.Terminal
end

/-! # Computing the complete dictionary header vector from the original control rows -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Header

open Coloring Dictionary
open scoped Classical
variable {F : Type} [Field F] (S : Scheme F) (V t : ℕ)

def arity := (key S).width + (header S).width
private def mapLabel (A B : Format) (f : A.obj → B.obj) :=
  lookup F A B (fun x y => if f x = y then 1 else 0)

def label := mapLabel (F:=F) (key S) (header S) (select S)

abbrev names := Format.vec S.m (.vec (n S) (key S))
abbrev lines := Format.vec S.m (line S)
def rowCost := 4 * (S.format.width + 34 * (names S).width) +
  2 ^ S.m * (2 ^ (n S) * (1 + (key S).width + (header S).width))

variable {S V t} {u v c : ℕ} {L : Set (Table F)}

theorem rows_net (hu : 3 ≤ u) (ha : arity S ≤ u) (hl : label S ∈ L) :
    Map F u L S.format (lines S) (row S) (rowCost S) := by
  have a : Circuit F S.format (names S) (labels S) (S.format.width + 34 * (names S).width) := by
    apply Window.Tile.project_const
    rintro ⟨i, j, k|k⟩
    · exact .inl ⟨(i, .inr ((Match.rowIndex S.h S.k j).1, k)), fun _ => rfl⟩
    · exact .inr ⟨(Format.addr S.k).code (Match.rowIndex S.h S.k j).2 k, fun _ => rfl⟩
  have b : Map F u L (key S) (header S) (select S) (1 + (key S).width + (header S).width) :=
    Kernel.lookup ha hl
  exact (Map.circuit hu a).comp (Map.vec _ fun _ : B S.m => Map.vec _ fun _ : B (n S) => b)

private theorem unary {A : Format} {δ : ℕ} (hw : A.width ≤ δ) (f : Bool → A.obj) :
    Cheap F 0 δ .bit A f 2 := by
  have dep : Install.Depends (A.code ∘ f ∘ Format.bit.code.symm) 1 := by
    intro i
    refine ⟨Finset.univ, le_rfl, fun x y he => ?_⟩
    rw [funext (fun j => he j (Finset.mem_univ _))]
  refine ⟨_, dep.bnet F, ?_⟩
  change 1 + A.width + (1 + 34 * A.width) ≤ _
  ring_nf
  omega

def scale (S : Scheme F) (t : ℕ) := wordSize S t + (header S).width

private theorem host :
    Cheap F (n S) (scale S t) (line S) (.pair (.addr (wordSize S t)) (line S))
      (fun x => (length S t x, pack S x)) 50 := by
  let δ := scale S t
  have hn : n S + 1 ≤ δ := by unfold δ scale wordSize; omega
  have he : S.e + t + 1 ≤ δ := by unfold δ scale wordSize; omega
  have hh : (header S).width ≤ δ := Nat.le_add_left _ _
  have hw : (header S).width ≤ 2 ^ 0 * (100 + δ) ^ 1 := by simp only [pow_zero, one_mul, pow_one]; omega
  have get := (Cheap.id F hw).fst
  have fl := get.comp (unary (F:=F) (A:=.addr 1) (δ:=δ) (by rw [Format.width_addr]; omega) flag)
  have sz := get.comp (unary (F:=F) (A:=.addr (S.e + t + 1)) (by rw [Format.width_addr]; exact he) (amount S t))
  have len := (Cheap.map _ fun _ : B (n S) => sz).comp ((cheap_total F (n S) (S.e + t + 1)).widen he)
  have σ := (Cheap.map _ fun _ : B (n S) => fl).comp ((cheap_order F (n S) 1).widen hn)
  have hd : (line S).width ≤ 2 ^ (n S) * (100 + δ) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have sorted := ((Cheap.id F hd).pair σ).comp (Cheap.lookup F (n S) δ (header S) (by omega) hh)
  exact (len.pair sorted).mono (by decide)

def localCost (S : Scheme F) (t : ℕ) :=
  4 * (2 ^ S.m * (2 ^ (n S) * (100 + scale S t) ^ 50) + 3 * (source S t).width)

theorem paired_net (hu : 3 ≤ u) (ha : arity S ≤ u) (hl : label S ∈ L) :
    Map F u L S.format (source S t) (paired S t) (rowCost S + localCost S t) := by
  let D := Format.vec S.m (.pair (.addr (wordSize S t)) (line S))
  have hw : D.width = (source S t).width := by simp [D, source, Redistribute.input, mul_add]
  have unzip : Circuit F D (source S t) (fun x => (fun i => (x i).1, fun i => (x i).2))
      (D.width + 2 * (source S t).width) := by
    apply Circuit.project (Sum.elim (fun p => (p.1, .inl p.2)) (fun p => (p.1, .inr p.2)))
    rintro x (i|i) <;> rfl
  obtain ⟨s, hs, hb⟩ := host (S:=S) (t:=t)
  have hc := (Circuit.map _ (fun _ : B S.m => hs)).comp unzip
  have hle : s ≤ 2 ^ (n S) * (100 + scale S t) ^ 50 := by omega
  have hm := Nat.mul_le_mul_left (2 ^ S.m) hle
  exact (rows_net hu ha hl).comp ((Map.circuit hu hc).mono (n:=localCost S t) (by unfold localCost; omega))

def cost (S : Scheme F) (V t v c : ℕ) := rowCost S + localCost S t +
    Redistribute.cost S.m (height S t) (wordSize S t) v c +
    4 * ((dest S V t).width + 2 * (headers S V t).width)

theorem realize (hu : 3 ≤ u) (ha : arity S ≤ u) (hl : label S ∈ L)
    (ht : Radix.Tag F S.m v c) (hv : (line S).width ≤ v) :
    Map F u L S.format (headers S V t) (eval S V t) (cost S V t v c) := by
  have a := paired_net (t:=t) hu ha hl
  have b := Redistribute.realize (L:=L) (w:=wordSize S t) (k:=height S t) (V:=V)
    hu ht (line S) hv (fun _ => pad S)
  have d : Circuit F (dest S V t) (headers S V t) (cut S V t)
      ((dest S V t).width + 2 * (headers S V t).width) :=
    Circuit.project (fun i => ⟨i.1.1, pick S V t i.1, i.2⟩) (fun _ _ => rfl)
  exact (a.comp b).comp (Map.circuit hu d)

end Unification.OmegaNetworks.Assembly.Terminal.Header
end

/-! # Header work is charged to hosts and the data charge is linear in bank capacity -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Header
open Coloring Dictionary

private theorem majorant (R x y H z d W : ℕ) (hR : 1000 ≤ R)
    (hx : x ≤ R) (hy : y ≤ R) (hh : H ≤ R) (hz : z ≤ R)
    (hd : d ≤ R) (hw : W + 1 ≤ R) :
    137 * x + 1 + 13 * y + 12 * z + 52 * H * y + 4 * d ^ 50 + 10000 * H * (W + 1) * (y + 1) ≤ R ^ 80 := by
  have hr : 0 < R := by omega
  have h₀ : 1 ≤ R ^ 50 := Nat.one_le_pow _ _ hr
  have h₁ : R ≤ R ^ 50 := Nat.le_pow (by decide)
  have h₂ : R ^ 2 ≤ R ^ 50 := Nat.pow_le_pow_right hr (by decide)
  have h₃ : R ^ 3 ≤ R ^ 50 := Nat.pow_le_pow_right hr (by decide)
  calc
    _ ≤ 137 * R + 1 + 13 * R + 12 * R + 52 * R * R + 4 * R ^ 50 + 10000 * R * R * (R + 1) := by gcongr
    _ = 1 + 162 * R + 10052 * R ^ 2 + 10000 * R ^ 3 + 4 * R ^ 50 := by ring
    _ ≤ 1000000 * R ^ 50 := by omega
    _ ≤ R ^ 2 * R ^ 50 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hR 2)
    _ = R ^ 52 := (pow_add R 2 50).symm
    _ ≤ R ^ 80 := Nat.pow_le_pow_right hr (by decide)

private theorem account (A M N H x y z d W P B V v c D E Y : ℕ)
    (hn : 0 < N) (hv : v ≤ N * y + P) (hc : c ≤ W * (M * v))
    (hD : D ≤ H * (M * (N * y))) (hE : E ≤ D) (hY : Y ≤ H * (2 * V)) :
    4 * (A + 34 * (M * (N * x))) + M * (N * (1 + x + y)) +
      4 * (M * (N * d ^ 50) + 3 * (M * z + M * (N * y))) +
      10000 * H * (c + M * (v + B)) + 4 * (D + 2 * E) + 40 * (E + Y) ≤
    4 * A + (M * (P + B) + M * N) * (137 * x + 1 + 13 * y + 12 * z + 52 * H * y + 4 * d ^ 50 + 10000 * H * (W + 1) * (y + 1)) + 80 * H * V := by
  have hm := Nat.le_mul_of_pos_right M hn
  have hg : c ≤ W * (M * (N * y + P + B)) := hc.trans (by gcongr; omega)
  have he := hE.trans hD
  calc
    _ ≤ 4 * (A + 34 * (M * (N * x))) + M * (N * (1 + x + y)) +
      4 * (M * (N * d ^ 50) + 3 * (M * N * z + M * (N * y))) +
      10000 * H * (W * (M * (N * y + P + B)) + M * (N * y + P + B)) +
      4 * (H * (M * (N * y)) + 2 * (H * (M * (N * y)))) + 40 * (H * (M * (N * y)) + H * (2 * V)) := by gcongr
    _ ≤ _ := by ring_nf; omega

variable {F : Type} {S : Scheme F} {V t v c P W : ℕ}

theorem cost_bound (hv : v ≤ (line S).width + P) (hc : c ≤ W * (2 ^ S.m * v)) :
    cost S V t v c + Dictionary.price S V t ≤
      4 * S.format.width + (2 ^ S.m * (P + (101 + S.m + wordSize S t) ^ 60) + 2 ^ (S.m + S.h + S.k))*
        (1000 + W + scale S t) ^ 80 + 80 * (height S t + 1) * V := by
  have hu := account S.format.width (2 ^ S.m) (2 ^ (n S)) (height S t + 1)
    (key S).width (header S).width (wordSize S t) (100 + scale S t) W P
    ((101 + S.m + wordSize S t) ^ 60) V v c (dest S V t).width (headers S V t).width
    (Fmt.payload S.m V (height S t)).width (Nat.two_pow_pos _) (by simpa only [line, Format.width_vec] using hv) hc
    (by simpa only [line, Format.width_vec] using width_dest S V t)
    (width_headers S V t) (Fmt.width_payload ..)
  have hb := majorant (1000 + W + scale S t) (key S).width (header S).width (height S t + 1)
    (wordSize S t) (100 + scale S t) W (by omega)
    (by simp only [scale, key, header, Format.width_pair]; omega)
    (by unfold scale; omega) (by unfold scale wordSize height n; omega)
    (by unfold scale; omega) (by omega) (by omega)
  have hn : 2 ^ (S.m + S.h + S.k) = 2 ^ S.m * 2 ^ (n S) := by rw [add_assoc, pow_add]
  rw [hn]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _) _)
  simpa only [cost, Dictionary.price, rowCost, localCost, names, source, Redistribute.input, Redistribute.cost,
    Redistribute.budget, line, Format.width_pair, Format.width_vec, Format.width_addr] using hu

end Unification.OmegaNetworks.Assembly.Terminal.Header
end

/-! # Reading reciprocal contacts from a matrix of address comparisons -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F)
abbrev LinkGrid := (Perm (S.m + (S.d + 1))).pair (Flags S)
def links (r : S.format.obj) : (LinkGrid S).obj := (perm S r, flags S r)

namespace Links
local notation "m" => S.m
local notation "d" => S.d
local notation "idx" => Match.rowIndex m (d + 1)

abbrev Rows := Neighborhood.Rows m (d + 1)
abbrev Mask := Neighborhood.Mask m (d + 1) (d + 1)
abbrev Query := Format.vec m (.vec (d + 1) (.vec d .bit))
abbrev Reply := Format.vec m (.vec (d + 1) (.addr (d + 1)))
abbrev Status := (Mask S).pair (Reply S)
abbrev Data := (Rows S).pair (Status S)

def query (x : (Mask S).obj) : (Query S).obj := fun v i j => x v i (hop (some j)) (hop none)
def reply (x : (Query S).obj) : (Reply S).obj := fun v i => reverseHop d (x v i)
def status (x : (Mask S).obj) : (Status S).obj := (x, reply S (query S x))
def data (x : (Rows S).obj) : (Data S).obj := (x, status S (Neighborhood.maskRows x x))
def self (x : (Data S).obj) (v : B m) (j : B (d + 1)) := x.2.1 v (hop none) j (hop none)

def finish (x : (Data S).obj) : (LinkGrid S).obj :=
  (fun i =>
    let j := idx i
    (idx).symm (x.1 j.1 j.2, if self S x j.1 j.2 then j.2 else x.2.2 j.1 j.2),
   fun i j => self S x i (hop (some j)))

theorem correct : finish S ∘ data S ∘ extended S = links S := by
  funext r
  have a (i : B m) (j : B (d + 1)) : self S (data S (extended S r)) i j = decide (extended S r i j = i) := by
    simp only [self, data, status, Neighborhood.maskRows, extended_self]
  have b (i : B m) (j : B (d + 1)) :
      (data S (extended S r)).2.2 i j = reverseHop d (fun k => decide ((r (extended S r i j)).1 k = i)) := by
    apply congrArg (reverseHop d)
    funext k
    simp only [query, Neighborhood.maskRows, extended_self, extended_peer]
  apply Prod.ext
  · funext i
    simp only [Function.comp_apply, finish, links, perm, a, b, decide_eq_true_eq]
    rfl
  · funext i j
    simp only [Function.comp_apply, finish, links, flags, a, extended_peer]

variable [Field F]

theorem extend_net : Circuit F S.format (Rows S) (extended S) (S.format.width + 34 * (Rows S).width) := by
  apply Window.Tile.project_const
  rintro ⟨v, i, k⟩
  by_cases h : (Match.rowIndex S.d 1 i).2 = 1
  · refine .inl ⟨(v, .inl ((Match.rowIndex S.d 1 i).1, k)), fun r => ?_⟩
    change (Format.addr m).code (extended S r v i) k = _
    rw [extended, ite_eq_left h]
    rfl
  · refine .inr ⟨(Format.addr m).code v k, fun r => ?_⟩
    change (Format.addr m).code (extended S r v i) k = _
    rw [extended, ite_eq_right h]

theorem query_net : Circuit F (Mask S) (Query S) (query S) ((Mask S).width + 2 * (Query S).width) :=
  Circuit.project (fun x => (x.1, x.2.1, hop (some x.2.2.1), hop none, x.2.2.2)) (fun _ _ => rfl)

theorem finish_net : Circuit F (Data S) (LinkGrid S) (finish S) ((Data S).width + 68 * (LinkGrid S).width) := by
  let A := Data S
  let C := LinkGrid S
  have he : Install.Depends (C.code ∘ finish S ∘ A.code.symm) 2 := by
    have pin (i : C.pins) (j : A.pins) (h : ∀ x, C.code (finish S x) i = A.code x j) :
        ∃ s : Finset A.pins, s.card ≤ 2 ∧ ∀ x y, (∀ l ∈ s, x l = y l) →
          (C.code ∘ finish S ∘ A.code.symm) x i = (C.code ∘ finish S ∘ A.code.symm) y i := by
      refine ⟨{j}, by simp, fun x y he => ?_⟩
      simp only [Function.comp_apply, h, Equiv.apply_symm_apply]
      exact he j (by simp)
    rintro (⟨i, t⟩|⟨j, k, ⟨⟩⟩)
    · let v := (idx i).1
      let w := (idx i).2
      obtain ⟨k, hk⟩ := Match.append_pin m (d + 1) t
      cases k with
      | inl k =>
        exact pin _ (.inl (v, w, k)) (fun x => hk _ _)
      | inr k =>
        let j : A.pins := .inr (.inl (v, hop none, w, hop none, ()))
        let l : A.pins := .inr (.inr (v, w, k))
        have eq (x : A.obj) : C.code (finish S x) (.inl (i, t)) =
            if A.code x j then (Format.addr (d + 1)).code w k else A.code x l := by
          change (Format.addr _).code ((idx).symm (x.1 v w, if self S x v w then w else x.2.2 v w)) t = _
          rw [hk]
          change (Format.addr (d + 1)).code (if self S x v w then w else x.2.2 v w) k =
            if self S x v w then _ else _
          split <;> rfl
        refine ⟨{j, l}, Finset.card_le_two, fun x y h => ?_⟩
        simp only [Function.comp_apply, eq, Equiv.apply_symm_apply, h j (by simp), h l (by simp)]
    · exact pin _ (.inr (.inl (j, hop none, hop (some k), hop none, ()))) (fun _ => rfl)
  exact he.bnet F

end Links
end Unification.OmegaNetworks.Assembly.Terminal
end

/-!
# Cost of constructing the terminal contact permutation

A shared mask compares only addresses in the host's neighborhood.
Recover each reciprocal index from the unique successful comparison.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring Links
open scoped Classical

variable {F : Type} (S : Scheme F)

local notation "m" => S.m
local notation "d" => S.d
local notation "t" => (S.m + 2 ^ (S.d + 1))
local notation "W" => (2 ^ m * (100 + t) ^ 24)

def linkCost := S.format.width + 512 * W

private theorem product (x y z : ℕ) (hx : x ≤ 100 + t) (hy : y ≤ 100 + t) (hz : z ≤ 100 + t) :
    2 ^ m * (x * (y * z)) ≤ W := by
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (100 + t) * ((100 + t) * (100 + t)) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
    _ = (100 + t) ^ 3 := by rw [pow_succ' (100 + t) 2, pow_two]
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by decide)

private theorem bounds :
    (Query S).width ≤ W ∧ (Reply S).width ≤ W ∧ (LinkGrid S).width ≤ 2 * W ∧
      2 ^ m * (2 ^ (d + 1) * (100 * (2 ^ d) ^ 2)) ≤ 100 * W := by
  have hs : 2 ^ (d + 1) ≤ 100 + t := (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have hd : 2 ^ d ≤ 100 + t := (Nat.pow_le_pow_right (by decide) (Nat.le_succ d)).trans hs
  have h₁ : 1 ≤ 100 + t := (by decide : 1 ≤ 100).trans (Nat.le_add_right ..)
  have ha : m + (d + 1) ≤ 100 + t :=
    (Nat.add_le_add_left Nat.lt_two_pow_self.le m).trans (Nat.le_add_left ..)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Query, Format.width_vec, Format.width_vec, Format.width_vec, Format.width_bit]
    exact product S _ _ _ hs hd h₁
  · rw [Reply, Format.width_vec, Format.width_vec, Format.width_addr]
    simpa only [mul_one] using product S _ _ 1 hs ((Nat.le_add_left _ _).trans ha) h₁
  · rw [LinkGrid, Format.width_pair, Perm, Flags, Format.width_vec, Format.width_addr, Format.width_vec,
      Format.width_vec, Format.width_bit, pow_add, mul_assoc, two_mul]
    have hP := product S _ _ 1 hs ha h₁
    have hQ := product S _ _ 1 hd h₁ h₁
    simp only [mul_one] at hP hQ ⊢
    exact Nat.add_le_add hP hQ
  · rw [mul_left_comm (2 ^ (d + 1)) 100, mul_left_comm (2 ^ m) 100, pow_two]
    exact Nat.mul_le_mul_left 100 (product S _ _ _ hs hd hd)

private theorem assemble [Field F] {A B C : Format} {f : (A.pair A).obj → B.obj}
    {g : B.obj → C.obj} {k l w : ℕ}
    (first : Circuit F (A.pair A) B f k) (next : Circuit F B C g l)
    (hk : (A.pair A).width + B.width + k ≤ w) (hl : l ≤ 104 * w) :
    Circuit F A (A.pair (B.pair C)) (fun x => (x, f (x, x), g (f (x, x)))) (200 * w) := by
  have h := Circuit.id F A
  refine (h.pair (((h.pair h).comp first).comp ((Circuit.id F B).pair next))).mono ?_
  rw [Format.width_pair] at hk
  omega

private theorem mask_net [Field F] : ∃ a,
    Circuit F ((Rows S).pair (Rows S)) (Mask S) (fun x => Neighborhood.maskRows x.1 x.2) a ∧
    ((Rows S).pair (Rows S)).width + (Mask S).width + a ≤ W :=
  Neighborhood.cheap_maskRows F (Nat.le_add_right m (2 ^ (d + 1)))
    (Nat.le_add_left (2 ^ (d + 1)) m) (Nat.le_add_left (2 ^ (d + 1)) m)

private theorem twice [Field F] {A B : Format} {f : A.obj → B.obj} {c : ℕ}
    (h : Circuit F A B f c) (i j : ℕ) :
    Circuit F (.vec i (.vec j A)) (.vec i (.vec j B)) (fun x v y => f (x v y)) (2 ^ i * (2 ^ j * c)) :=
  Circuit.map _ fun _ => Circuit.map _ fun _ => h

private theorem r_net [Field F] : Circuit F (Query S) (Reply S) (Links.reply S) (2 ^ m * (2 ^ (d + 1) * (100 * (2 ^ d) ^ 2))) := by
  unfold Links.reply Query Reply
  exact twice (reverseNet F d) m (d + 1)

private theorem data_net [Field F] : Circuit F (Rows S) (Links.Data S) (Links.data S) (200 * W) := by
  obtain ⟨a, k, h⟩ := mask_net S
  have hl : (Mask S).width + 2 * (Query S).width + 2 ^ m * (2 ^ (d + 1) * (100 * (2 ^ d) ^ 2)) ≤ 104 * W := by
    obtain ⟨h₁, _, _, h₄⟩ := bounds S
    omega
  have h' := assemble k ((query_net S).comp (r_net S)) h hl
  simp only [Function.comp_apply] at h'
  unfold Links.data Links.status Links.Data Links.Status
  exact h'

theorem links_net [Field F] : Circuit F S.format (LinkGrid S) (links S) (linkCost S) := by
  rw [← correct]
  refine ((extend_net S).comp ((data_net S).comp (finish_net S))).mono ?_
  obtain ⟨_, _, h⟩ := mask_net S
  obtain ⟨_, h₂, h₃, _⟩ := bounds S
  rw [Format.width_pair] at h
  unfold linkCost
  rw [Links.Data, Format.width_pair, Links.Status, Format.width_pair]
  omega

end Unification.OmegaNetworks.Assembly.Terminal
end

/-!
# Uniform cost scales of the terminal contraction

Host names, station labels and physical payloads have separate
coefficients. Each estimate is uniform over fields and schemes.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Rates
open BatchDescent.Phase Rounds.Contraction

structure Size where
  F : Type
  [field : Field F]
  S : Scheme F
  W : Prices F
  V : ℕ
  t : ℕ
  V' : ℕ
  k' : ℕ

attribute [instance] Size.field

namespace Size
variable (i : Size)

abbrev k := height i.S i.t
abbrev w := max i.k i.k' + 1
abbrev p := i.S.d + 1
abbrev n := i.S.spanRows
abbrev B := 1000 + i.W.W + i.k + i.k'
abbrev T := i.B + 2 ^ i.S.d + i.S.ℓ
abbrev M := i.T + i.S.m + i.W.w + i.W.w ^ i.W.power
abbrev hosts := 2 ^ i.S.m
abbrev spans := i.hosts * 2 ^ i.n
abbrev volume := i.V + i.V'
abbrev bound (K : ℕ) := i.hosts * i.M ^ K + i.spans * i.T ^ K + i.volume * i.B ^ K

theorem b_two : 2 ≤ i.B := by unfold B; omega
theorem bt : i.B ≤ i.T := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
theorem tm : i.T ≤ i.M := by unfold M; omega
theorem t_two : 2 ≤ i.T := i.b_two.trans i.bt
theorem m_two : 2 ≤ i.M := i.t_two.trans i.tm
end Size

abbrev Outer := Poly Size.B
abbrev Short := Poly Size.T
abbrev Long := Poly Size.M
def Work (f : Size → ℕ) := ∃ K, ∀ i, f i ≤ i.bound K

variable {f g : Size → ℕ}
theorem Outer.short (h : Outer f) : Short f := h.grow Size.bt
theorem Short.long (h : Short f) : Long f := h.grow Size.tm
theorem Outer.long (h : Outer f) : Long f := h.short.long

theorem num (a : ℕ) : Outer (fun _ => a) := Poly.const Size.b_two a
theorem k : Outer Size.k := Poly.of_le Size.b_two fun i => by unfold Size.B; omega
theorem k' : Outer Size.k' := Poly.of_le Size.b_two fun i => by unfold Size.B; omega
theorem w : Outer Size.w := Poly.of_le Size.b_two fun i => by unfold Size.B Size.w; omega
theorem rate : Outer (fun i => i.W.W) := Poly.of_le Size.b_two fun i => by unfold Size.B; omega
theorem n : Outer Size.n := k.mono fun i => by unfold Size.k Size.n height Scheme.spanRows; omega
theorem neighbors : Short (fun i => 2 ^ i.S.d) := Poly.of_le Size.t_two fun i => by unfold Size.T; omega
theorem d : Short (fun i => i.S.d) := neighbors.of_exp
theorem labels : Short (fun i => i.S.ℓ) := Poly.of_le Size.t_two fun _ => Nat.le_add_left ..
theorem p : Short Size.p := d.add (num 1).short
theorem links : Short (fun i => 2 ^ i.p) := by simpa only [Size.p, pow_succ] using neighbors.mul (num 2).short
theorem m : Long (fun i => i.S.m) := Poly.of_le Size.m_two fun i => by unfold Size.M; omega
theorem limit : Long (fun i => i.W.w) := Poly.of_le Size.m_two fun i => by unfold Size.M; omega
theorem threshold : Long (fun i => i.W.w ^ i.W.power) :=
  Poly.of_le Size.m_two fun i => by unfold Size.M; omega

namespace Work
theorem mono (hf : Work f) (h : ∀ i, g i ≤ f i) : Work g :=
  let ⟨s, hs⟩ := hf
  ⟨s, fun i => (h i).trans (hs i)⟩

theorem add (hf : Work f) (hg : Work g) : Work (fun i => f i + g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨max s t + 1, fun i => (Nat.add_le_add (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_add_add_comm, add_add_add_comm (i.hosts * _ ^ s), ← mul_add, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.m_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.t_two ..)))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.b_two ..))

theorem mul (hf : Work f) (hg : Outer g) : Work (fun i => f i * g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg.bound
  refine ⟨s + t, fun i => (Nat.mul_le_mul (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_mul, add_mul]
  simp only [mul_assoc, pow_add]
  gcongr
  · exact i.bt.trans i.tm
  · exact i.bt

theorem scale (hf : Work f) (hg : Outer g) : Work (fun i => g i * f i) :=
  (hf.mul hg).mono fun _ => (mul_comm ..).le

theorem hosts (hf : Long f) : Work (fun i => i.hosts * f i) :=
  let ⟨s, hs⟩ := hf.bound
  ⟨s, fun i => (Nat.mul_le_mul_left _ (hs i)).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))⟩

theorem spans (hf : Short f) : Work (fun i => i.spans * f i) :=
  let ⟨s, hs⟩ := hf.bound
  ⟨s, fun i => (Nat.mul_le_mul_left _ (hs i)).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))⟩

theorem volume (hf : Outer f) : Work (fun i => i.volume * f i) :=
  let ⟨s, hs⟩ := hf.bound
  ⟨s, fun i => (Nat.mul_le_mul_left _ (hs i)).trans (Nat.le_add_left ..)⟩
end Work

end Unification.OmegaNetworks.Assembly.Terminal.Rates
end

/-! # Uniform bound for constructing and evaluating the terminal dictionary -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Rates
open Coloring

namespace Size
variable (i : Size)
abbrev v := (Header.line i.S).width + i.W.w ^ i.W.power
abbrev c := i.W.W * (2 ^ i.S.m * i.v)
abbrev header := Header.cost i.S i.V i.t i.v i.c
abbrev dictionary := Dictionary.price i.S i.V i.t
abbrev inner := (Fmt.payload i.S.m i.V i.k).width
abbrev outer := (Fmt.payload i.S.m i.V' i.k').width

theorem stations : 2 ^ (i.S.m + i.S.h + i.S.k) ≤ i.spans := by
  rw [add_assoc, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))

end Size

theorem format : Work (fun i => i.S.format.width) := by
  refine ((Work.hosts (neighbors.long.mul m)).add (Work.spans labels)).mono fun i => ?_
  rw [Scheme.format, Fmt.width_rows, Format.width_addr, mul_add, ← mul_assoc (2 ^ i.S.m) (2 ^ i.S.h)]
  have he : 2 ^ i.S.h ≤ 2 ^ i.n := Nat.pow_le_pow_right (by decide) (by unfold Size.n Scheme.spanRows; omega)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)) _

theorem inner : Work Size.inner := by
  refine (Work.volume ((k.add (num 1)).mul (num 2))).mono fun i => ?_
  refine (Fmt.width_payload ..).trans ?_
  rw [← mul_assoc, mul_comm _ i.V]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem outer : Work Size.outer := by
  refine (Work.volume ((k'.add (num 1)).mul (num 2))).mono fun i => ?_
  refine (Fmt.width_payload ..).trans ?_
  rw [← mul_assoc, mul_comm _ i.V']
  exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

private theorem word : Outer (fun i => Header.wordSize i.S i.t) :=
  (k.add (num 1)).mono fun i => by unfold Header.wordSize Header.n Size.k height; omega

private theorem scale : Short (fun i => Header.scale i.S i.t) := by
  have hk : Outer (fun i => i.S.k) := n.mono fun i => by unfold Size.n Scheme.spanRows; omega
  refine (word.short.add ((num 1).short.add (labels.add hk.short))).mono fun i => ?_
  simp only [Header.scale, Dictionary.header, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]

theorem both : Work (fun i => i.header + i.dictionary) := by
  have factor := ((((num 1000).short.add rate.short).add scale).pow 80)
  have total := threshold.add ((((num 101).long.add m).add word.long).pow 60)
  have names := Work.hosts (total.mul (Short.long factor))
  have rows := Work.spans factor
  have bits := Work.volume ((num 80).mul (k.add (num 1)))
  refine (((format.scale (num 4)).add (names.add rows)).add bits).mono fun i => ?_
  refine (Header.cost_bound (S:=i.S) (V:=i.V) (t:=i.t) (v:=i.v) (c:=i.c)
    (P:=i.W.w ^ i.W.power) (W:=i.W.W) le_rfl le_rfl).trans ?_
  rw [add_mul, mul_assoc (2 ^ i.S.m), mul_comm _ i.V]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ i.stations) _) _) (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

theorem header : Work Size.header := both.mono fun _ => Nat.le_add_right ..
theorem dictionary : Work Size.dictionary := both.mono fun _ => Nat.le_add_left ..
theorem headers : Work (fun i => (Dictionary.headers i.S i.V i.t).width) :=
  dictionary.mono fun i => by unfold Size.dictionary Dictionary.price; omega

end Unification.OmegaNetworks.Assembly.Terminal.Rates
end

/-! # Uniform terminal contraction cost -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Rates
open Coloring Rounds.Contraction

abbrev Size.instruction (i : Size) := Terminal.instruction i.S i.V i.t i.p i.w i.n
abbrev Size.price (i : Size) := Terminal.price i.W i.S i.V i.t i.V' i.k' i.p i.w i.n

private theorem script (a : Size → ℕ) (ha : Short a) (he : Short (fun i => 2 ^ a i)) :
    Work (fun i => (Payload.Script i.S.m i.S.m (a i) i.w i.n).width) := by
  have row := Work.hosts (Short.long (w.short.add (he.mul w.short)))
  have span := Work.spans (ha.add ((num 3).short.mul w.short))
  have peer := Work.hosts (he.long.mul (m.add ha.long))
  refine (((row.add span).scale (num 2)).add peer).mono fun i => ?_
  simp only [Payload.Script, PeerLayout.input, PeerLayout.lengths, Fragments.Entry, Intervals.span,
    Format.width_pair, Format.width_vec, Format.width_addr, Size.spans, Size.hosts, pow_add]
  rw [Format.width_addr]
  exact le_of_eq (by ring)

theorem instruction : Work (fun i => i.instruction.width) := by
  have h := script Size.p p links
  have e := script (fun _ => 0) (num 0).short (num 1).short
  refine ((h.add e).add headers).mono fun i => ?_
  rw [Size.instruction, Terminal.instruction, Format.width_pair, Format.width_pair]

private theorem shipping (X J a : Size → ℕ) (hx : ∀ i, X i ≤ i.volume)
    (hj : Outer J) (ha : Short a) (he : Short (fun i => 2 ^ a i)) :
    Work (fun i => i.W.shipment i.inner i.S.m i.V i.k i.S.m (X i) (J i) (a i) i.w i.n) := by
  obtain ⟨K, hK⟩ := Prices.shipment_le
  have b := (((num 1000).add rate).add k).add hj
  have s := (((Outer.short b).add ha).add w.short).add n.short
  have l := ((((Short.long s).add m).add m).add limit).add threshold
  have posts := (num 2).short.mul he
  have names := Work.hosts ((Short.long posts).mul (l.pow K))
  have rows := Work.spans (posts.mul (s.pow K))
  have bits := Work.volume ((num 2).mul (b.pow K))
  refine (((inner.scale (num 4)).add (names.add rows)).add bits).mono fun i => ?_
  refine (hK i.F i.W i.inner i.S.m i.V i.k i.S.m (X i) (J i) (a i) i.w i.n).trans ?_
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    unfold Size.spans Size.hosts
    exact le_of_eq (by ring)
  · have hv := Nat.add_le_add (show i.V ≤ i.volume from Nat.le_add_right ..) (hx i)
    rw [← Nat.mul_two] at hv
    exact (Nat.mul_le_mul_right _ hv).trans_eq (mul_assoc ..)

theorem price : Work Size.price := by
  have a := shipping Size.V Size.k Size.p (fun _ => Nat.le_add_right ..) k p links
  have b := shipping Size.V' Size.k' (fun _ => 0) (fun _ => Nat.le_add_left ..) k' (num 0).short (num 1).short
  exact (((a.add b).add dictionary).add (((instruction.add outer).add inner).scale (num 64)))

theorem total : ∃ K, ∀ i : Size, i.header + i.price ≤
    2 ^ i.S.m * (i.M ^ K + 2 ^ i.n * i.T ^ K) + (i.V + i.V') * i.B ^ K := by
  obtain ⟨K, hK⟩ := header.add price
  exact ⟨K, fun i => (hK i).trans_eq (by unfold Size.bound Size.spans Size.hosts Size.volume; ring)⟩

end Unification.OmegaNetworks.Assembly.Terminal.Rates
end

/-! # Emitting a script whose contacts are part of the input -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Emit
open Coloring SpanPlan
variable (m p w n : ℕ)
local notation "P" => Perm (m + p)
local notation "C" => Payload.Script m m p w n
local notation "E" => Ports m m (entries w p n) (entries w p n)

abbrev source := (P).pair E
def emit (z : (source m p w n).obj) : (C).obj := SpanPlan.emit z.1 z.2
def cost := (P).width + emitCost m m w p n + (((P).pair C).width + 2 * (C).width)

theorem circuit (F : Type) [Field F] : Circuit F (source m p w n) C (emit m p w n) (cost m p w n) := by
  let g : ((P).pair C).obj → (C).obj := fun z => ((z.2.1.1, z.1), z.2.2)
  have patch : Circuit F ((P).pair C) C g
      (((P).pair C).width + 2 * (C).width) := by
    let atBit : (C).pins → ((P).pair C).pins
      | .inl (.inl i) => .inr (.inl (.inl i))
      | .inl (.inr i) => .inl i
      | .inr i => .inr (.inr i)
    exact Circuit.project atBit (by rintro _ ((i|i)|i) <;> rfl)
  have write := emit_net (m:=m) (m':=m) (w:=w) (p:=p) (n:=n) id F
  have eq : g ∘ Prod.map id (SpanPlan.emit (m:=m) (m':=m) (w:=w) (p:=p) (n:=n) id) =
      emit m p w n := by
    funext x
    simp only [g, emit, SpanPlan.emit, SpanPlan.assemble, Function.comp_apply, Prod.map, id_eq]
  rw [← eq]
  exact ((Circuit.id F P).par write).comp patch

end Unification.OmegaNetworks.Assembly.Terminal.Emit
end

/-! # Extracting exterior bits from padded station records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Outer
open Coloring SpanPlan

abbrev input (m z w n : ℕ) :=
  Format.pair (.vec m (entries w z n)) (.vec m (entries w 0 n))

private abbrev middle (m z w n : ℕ) :=
  Format.pair (.vec m (SpanPlan.Row w z n)) (.vec m (SpanPlan.Row w 0 n))

variable {m z w n : ℕ}

def outgoing (a : (entries w z n).obj) (b : (entries w 0 n).obj) : (Input w 0 n).obj :=
  fun i => ((b i).1, (b i).2.1, (b i).2.2, (offsets a i).2.2.2)

def script (x : (input m z w n).obj) : (Payload.Script m m 0 w n).obj :=
  SpanPlan.assemble (SpanPlan.total ∘ x.1) (SpanPlan.total ∘ x.2) (fun i => outgoing (x.1 i) (x.2 i)) (offsets ∘ x.2) id

private def gather (x : (middle m z w n).obj) : (Payload.Script m m 0 w n).obj :=
  organize id (fun i => ((x.1 i).1, (x.2 i).2.1, fun j =>
    let u := (x.2 i).2.2 j
    (u.1, u.2.1, u.2.2.1, ((x.1 i).2.2 j).2.2.2)), x.2)

private def price (w p n : ℕ) := 2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140

def cost (m z w n : ℕ) :=
  2 ^ m * price w z n + 2 ^ m * price w 0 n +
    ((middle m z w n).width + 34 * (Payload.Script m m 0 w n).width)

private theorem gather_eq : gather ∘ Prod.map (fun (x : (Format.vec m (entries w z n)).obj) i => compile (x i))
    (fun (x : (Format.vec m (entries w 0 n)).obj) i => compile (x i)) = script := by
  rfl

private theorem final (F : Type) [Field F] : Circuit F (middle m z w n) (Payload.Script m m 0 w n) gather
    ((middle m z w n).width + 34 * (Payload.Script m m 0 w n).width) := by
  apply Window.Tile.project_const
  rintro ((((⟨i, j⟩|⟨i, j⟩)|(⟨i, j⟩|⟨i, j⟩))|⟨i, j⟩)|⟨i, k, j|j|j|j⟩|⟨i, j⟩)
  · exact .inl ⟨.inl (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr _).code i j, fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr (k, .inl j))), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr (k, .inr (.inl j)))), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr (k, .inr (.inr (.inl j))))), fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr (.inr (k, .inr (.inr (.inr j))))), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr j)), fun _ => rfl⟩

theorem circuit (F : Type) [Field F] (m z w n : ℕ) :
    Circuit F (input m z w n) (Payload.Script m m 0 w n) script (cost m z w n) := by
  have stage (p : ℕ) : Circuit F (entries w p n) (SpanPlan.Row w p n) compile (price w p n) := by
    obtain ⟨k, hk, he⟩ := cheap_entries F w p n
    exact hk.mono (by unfold price; omega)
  have out := ((Circuit.map _ (fun _ : B m => stage z)).par (Circuit.map _ (fun _ : B m => stage 0))).comp (final F)
  rw [gather_eq] at out
  exact out

end Unification.OmegaNetworks.Assembly.Terminal.Outer
end

/-! # Compiling both terminal payload scripts on the three cost scales -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Rates
open Coloring

private def effort (i : Size) (a : ℕ) := 2 ^ i.S.m * (2 ^ (i.n + a) * (100 + (2 * i.n + a + i.w)) ^ 140)

private theorem compile (a : Size → ℕ) (ha : Short a) (he : Short (fun i => 2 ^ a i)) :
    Work (fun i => effort i (a i)) := by
  have step := (num 100).short.add ((((num 2).short.mul n.short).add ha).add w.short)
  refine (Work.spans (he.mul (step.pow 140))).mono fun i => ?_
  simp only [effort, Size.spans, Size.hosts, pow_add, mul_assoc, le_refl]

private theorem rows {a : Size → ℕ} (h : Work (fun i => effort i (a i))) :
    Work (fun i => (Format.vec i.S.m (SpanPlan.Row i.w (a i) i.n)).width) := by
  refine h.mono fun i => ?_
  obtain ⟨s, _, hs⟩ := SpanPlan.cheap_entries i.F i.w (a i) i.n
  rw [Format.width_vec]
  exact Nat.mul_le_mul_left _ (le_trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) hs)

private theorem internal : Work (fun i => (Payload.Script i.S.m i.S.m i.p i.w i.n).width) := by
  refine instruction.mono fun i => ?_
  unfold Size.instruction Terminal.instruction
  simp only [Format.width_pair]
  omega

private theorem external : Work (fun i => (Payload.Script i.S.m i.S.m 0 i.w i.n).width) := by
  refine instruction.mono fun i => ?_
  unfold Size.instruction Terminal.instruction
  simp only [Format.width_pair]
  omega

theorem names : Work (fun i => (Perm (i.S.m + i.p)).width) := by
  refine internal.mono fun i => ?_
  unfold Payload.Script PeerLayout.input Perm
  simp only [Format.width_pair]
  omega

theorem emit : Work (fun i => Emit.cost i.S.m i.p i.w i.n) := by
  have h := compile Size.p p links
  have r := rows h
  have write := (h.add h).add ((r.add r).add (internal.scale (num 34)))
  have patch := (names.add internal).add (internal.scale (num 2))
  refine ((names.add write).add patch).mono fun i => ?_
  simp only [Emit.cost, SpanPlan.emitCost, SpanPlan.Ports, effort, Format.width_pair, add_mul, le_refl]

theorem project : Work (fun i => Terminal.Outer.cost i.S.m i.p i.w i.n) := by
  have a := compile Size.p p links
  have b := compile (fun _ => 0) (num 0).short (num 1).short
  refine ((a.add b).add (((rows a).add (rows b)).add (external.scale (num 34)))).mono fun i => ?_
  change effort i i.p + effort i 0 +
    ((Format.pair (.vec i.S.m (SpanPlan.Row i.w i.p i.n)) (.vec i.S.m (SpanPlan.Row i.w 0 i.n))).width +
      34 * (Payload.Script i.S.m i.S.m 0 i.w i.n).width) ≤ _
  rw [Format.width_pair]

end Unification.OmegaNetworks.Assembly.Terminal.Rates
end

/-! # Exterior channel extents in span order -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Outer
open Finset Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {V k w : ℕ}
  {u : SpanPlan.Rows S.m w 0 S.spanRows}

structure Aligned (S : Scheme F) (r : S.format.obj) (u : SpanPlan.Rows S.m w 0 S.spanRows) : Prop where
  size : ∀ i j, SpanPlan.len (u i) j = S.extent r i j
  order : ∀ i j, SpanPlan.pos (u i) j = j

theorem zero (i : B 0) : i = 0 := Fin.eq_zero i

namespace Aligned
variable (ha : Aligned S r u) (h : S.Fits r V k) (hk : k < w)
include ha

theorem unique (v : B S.m) : SpanPlan.Unique (u v) := by
  intro i j _ _ _ he
  simpa only [ha.order] using he

include h hk

theorem small (v : B S.m) : (∑ j, SpanPlan.len (u v) j) < 2 ^ w := by
  simp_rw [ha.size, ← S.load_eq]
  exact (h.2 v).trans_lt (Nat.pow_lt_pow_right (by decide) hk)

theorem fits (v : B S.m) : SpanPlan.Fits (u v) :=
  fun _ => (sum_le_sum_of_subset (subset_univ _)).trans_lt (ha.small h hk v)

theorem length (v : B S.m) : (((SpanPlan.pack (u v)).1 0).val) = S.load r v := by
  rw [SpanPlan.lengths _ (ha.fits h hk _) 0, S.load_eq]
  change (∑ j with SpanPlan.port (u v) j = 0, SpanPlan.len (u v) j) = _
  simp [zero, ha.size]

theorem start (v : B S.m) (j : B S.spanRows) : SpanPlan.start (u v) j = S.start r v j := by
  rw [SpanPlan.start, SpanPlan.starts _ (ha.fits h hk _), Scheme.start]
  change (∑ i with SpanPlan.port (u v) i = SpanPlan.port (u v) j ∧
    SpanPlan.pos (u v) i < SpanPlan.pos (u v) j, SpanPlan.len (u v) i) = _
  simp only [zero, true_and, ha.order, ha.size]

theorem at_bit (i : S.exposed r) :
    let v := S.owner r i
    let j := S.spanIndex i.val.1
    Payload.Script.At (SpanPlan.pack (u v)).2 0 (S.index r h i).2.val
      (SpanPlan.offset (u v) j + i.val.2.val) := by
  intro v j
  apply SpanPlan.Hit.at_bit
  refine ⟨j, i.val.2.val, zero _, ?_, ?_, rfl⟩
  · rw [ha.size]
    simp [j, v, Scheme.extent, Scheme.owner, i.property]
  · rw [ha.start h hk, S.index_val]

end Aligned
end Unification.OmegaNetworks.Assembly.Terminal.Outer
end

/-! Permute whole padded chunks, fixing each zero-width or exterior span. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj)

def partner (s : S.Span) := if S.width r s = 0 then s else (S.peer r s).getD s

theorem partner_edge {s v : S.Span} (h : S.peer r s = some v) (hw : 0 < S.width r s) :
    partner S r s = v := by simp [partner, h, hw.ne']

theorem partner_cases (s : S.Span) : partner S r s = s ∨
    (S.peer r s = some (partner S r s) ∧ 0 < S.width r s) := by
  by_cases h : S.width r s = 0
  · exact .inl (ite_eq_left h)
  cases hs : S.peer r s with
  | none => simp [partner, h, hs]
  | some v => exact .inr ⟨by simp [partner, h, hs], Nat.pos_of_ne_zero h⟩

theorem partner_width (ok : S.Proper r) (s : S.Span) : S.width r (partner S r s) = S.width r s := by
  rcases partner_cases S r s with h|⟨h, _⟩
  · rw [h]
  · exact (ok _ _ h).2.1.symm

theorem partner_inv (ok : S.Proper r) : Function.Involutive (partner S r) := by
  intro s
  rcases partner_cases S r s with h|⟨h, hp⟩
  · rw [h, h]
  · exact partner_edge _ _ (ok _ _ h).1 ((partner_width S r ok s).symm ▸ hp)

theorem partner_live (ok : S.Proper r) (s : S.Span) (h : Active S r s.1) :
    Active S r (partner S r s).1 := by
  rcases partner_cases S r s with he|⟨_, hp⟩
  · rwa [he]
  · exact ⟨(partner S r s).2, 0, (partner_width S r ok s).symm ▸ hp⟩

theorem partner_chunk (ok : S.Proper r) (t : ℕ) (s : S.Span) :
    chunk S r t (partner S r s) = chunk S r t s := by
  have hi : Active S r (partner S r s).1 ↔ Active S r s.1 :=
    ⟨fun h => by simpa only [partner_inv S r ok s] using partner_live S r ok _ h, partner_live S r ok s⟩
  simp only [chunk, hi]

variable (t : ℕ) {w z : ℕ}

def Lengths (a : SpanPlan.Entries S.m w z S.spanRows) : Prop :=
  ∀ s, (a s.1.1 (S.spanIndex s)).2.1.val = chunk S r t s

def endpoint (a : SpanPlan.Entries S.m w z S.spanRows) (s : S.Span) :=
  (Match.rowIndex S.m z).symm (s.1.1, (a s.1.1 (S.spanIndex s)).1)

structure Inner (peer : B (S.m + z) → B (S.m + z)) (send take : SpanPlan.Entries S.m w z S.spanRows) : Prop where
  bij : Function.Bijective peer
  lengths : Lengths S r t send
  paired : ∀ s, send s.1.1 (S.spanIndex s) =
    ((take s.1.1 (S.spanIndex s)).1, (take s.1.1 (S.spanIndex s)).2.1, S.spanIndex (partner S r s))
  order : ∀ s, (take s.1.1 (S.spanIndex s)).2.2 = S.spanIndex s
  contacts : ∀ s, 0 < chunk S r t s → peer (endpoint S send s) = endpoint S take (partner S r s)

end Unification.OmegaNetworks.Assembly.Terminal
end

/-! The two sides of each contact reserve the same space in destination order. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Inner
open Coloring

variable {F : Type} {S : Scheme F} {r : S.format.obj} {t w z : ℕ}
  {peer : B (S.m + z) → B (S.m + z)} {send take : SpanPlan.Entries S.m w z S.spanRows}
  (h : Inner S r t peer send take) (ok : S.Proper r)

abbrev src (S : Scheme F) (z : ℕ) := Match.rowIndex S.m z
def dst := (Equiv.ofBijective peer h.bij).trans (src S z)

local notation "A" => Equiv.toEmbedding (src S z)
local notation "D" => Equiv.toEmbedding (dst h)
local notation "L" => SpanPlan.offsets ∘ send
local notation "R" => SpanPlan.offsets ∘ take

include h
theorem target_lengths : Lengths S r t take := by
  intro s
  have hh := h.lengths s
  rwa [h.paired] at hh

theorem send_order (s : S.Span) :
    (send s.1.1 (S.spanIndex s)).2.2 = S.spanIndex (partner S r s) := by rw [h.paired]

theorem taken (s : S.Span) (hs : 0 < chunk S r t s) :
    h.dst (endpoint S send s) =
      ((partner S r s).1.1, (take (partner S r s).1.1 (S.spanIndex (partner S r s))).1) := by
  change src S z (peer (endpoint S send s)) = _
  rw [h.contacts s hs]
  exact (src S z).apply_symm_apply _

theorem target_unique (v : B S.m) : SpanPlan.Unique (SpanPlan.offsets (take v)) := by
  have key (i : B S.spanRows) : (take v i).2.2 = i := by
    simpa only [Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan] using h.order (S.hostSpan (v, i))
  intro i j _ _ _ he
  exact (key i).symm.trans (he.trans (key j))

omit h in
private theorem source_endpoint (e : B (S.m + z)) (i : B S.spanRows)
    (hi : SpanPlan.port ((L) (src S z e).1) i = (src S z e).2) :
    endpoint S send (S.hostSpan ((src S z e).1, i)) = e := by
  simp only [endpoint, Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan]
  change (send _ _).1 = _ at hi
  rw [hi]
  exact (src S z).symm_apply_apply _

theorem is_pair {e : B (S.m + z)} {i j : B S.spanRows} (q : SpanPlan.Paired le_rfl A D (L) (R) e i j) :
    partner S r (S.hostSpan ((src S z e).1, i)) = S.hostSpan ((h.dst e).1, j) := by
  let s := S.hostSpan ((src S z e).1, i)
  have hp : 0 < chunk S r t s := by
    rw [← h.lengths s, S.spanIndex_hostSpan]
    exact q.left
  have he := h.taken s hp
  rw [source_endpoint (send := send) e i q.source] at he
  let v := S.hostSpan ((h.dst e).1, j)
  have ho : S.spanIndex (partner S r s) = S.spanIndex v := by
    rw [← h.send_order, ← h.order v]
    simp only [s, v, Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan]
    exact q.order
  exact S.hostSpan.symm.injective (Prod.ext (congrArg Prod.fst he).symm ho)

include ok
theorem source_unique (v : B S.m) : SpanPlan.Unique (SpanPlan.offsets (send v)) := by
  intro i j hi hj hc ho
  let s := S.hostSpan (v, i)
  let u := S.hostSpan (v, j)
  have hs : 0 < chunk S r t s := by rw [← h.lengths s, S.spanIndex_hostSpan]; exact hi
  have hu : 0 < chunk S r t u := by rw [← h.lengths u, S.spanIndex_hostSpan]; exact hj
  have hh : endpoint S send s = endpoint S send u := by
    simp only [endpoint, s, u, Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan]
    exact congrArg (fun a => (src S z).symm (v, a)) hc
  have ha := (h.taken s hs).symm.trans ((congrArg h.dst hh).trans (h.taken u hu))
  have hb : S.spanIndex (partner S r s) = S.spanIndex (partner S r u) := by
    rw [← h.send_order, ← h.send_order]
    simp only [s, u, Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan]
    exact ho
  have hv : (partner S r s).1.1 = (partner S r u).1.1 := by
    have eq := congrArg Prod.fst ha
    exact eq
  have eq : partner S r s = partner S r u :=
    S.hostSpan.symm.injective (Prod.ext hv hb)
  exact congrArg Prod.snd (S.hostSpan.injective ((partner_inv S r ok).injective eq))

theorem matched : SpanPlan.Match le_rfl A D (L) (R) := by
  intro e o
  let x := SpanPlan.offsets (send (src S z e).1)
  let y := SpanPlan.offsets (take (h.dst e).1)
  change SpanPlan.amount x (src S z e).2 o = SpanPlan.amount y (h.dst e).2 o
  have equal (s : S.Span) (hs : 0 < chunk S r t s)
      (he : endpoint S send s = e) (ho : S.spanIndex (partner S r s) = o) :
      SpanPlan.amount x (src S z e).2 o = SpanPlan.amount y (h.dst e).2 o := by
    have hv := h.taken s hs
    rw [he] at hv
    have hu : src S z e = (s.1.1, (send s.1.1 (S.spanIndex s)).1) := by
      rw [← he]; exact (src S z).apply_symm_apply _
    let a := partner S r s
    have A₁ := SpanPlan.amount_at _ (h.source_unique ok s.1.1) (S.spanIndex s) (hs.trans_eq (h.lengths s).symm)
    have A₂ := SpanPlan.amount_at _ (h.target_unique a.1.1) (S.spanIndex a)
      ((hs.trans_eq (partner_chunk S r ok t s).symm).trans_eq (h.target_lengths a).symm)
    unfold x y
    rw [hu, hv, ← ho]
    simp only [SpanPlan.port, SpanPlan.pos, SpanPlan.len, SpanPlan.offsets] at A₁ A₂
    rw [h.send_order s, h.lengths s] at A₁
    rw [h.order a, h.target_lengths a, partner_chunk S r ok] at A₂
    exact A₁.trans A₂.symm
  by_cases hs : 0 < SpanPlan.amount x (src S z e).2 o
  · obtain ⟨i, hi, hc, ho⟩ := SpanPlan.amount_pos _ _ _ hs
    let s := S.hostSpan ((src S z e).1, i)
    exact equal s (by rw [← h.lengths s, S.spanIndex_hostSpan]; exact hi)
      (source_endpoint (send := send) _ _ hc) (by rw [← h.send_order, S.spanIndex_hostSpan]; exact ho)
  by_cases ht : 0 < SpanPlan.amount y (h.dst e).2 o
  · obtain ⟨i, hi, hc, ho⟩ := SpanPlan.amount_pos _ _ _ ht
    let u := S.hostSpan ((h.dst e).1, i)
    let s := partner S r u
    have hp : 0 < chunk S r t s := by
      rw [partner_chunk S r ok, ← h.target_lengths u, S.spanIndex_hostSpan]
      exact hi
    have hv : partner S r s = u := partner_inv S r ok u
    apply equal s hp
    · apply h.dst.injective
      rw [h.taken s hp, hv, S.spanIndex_hostSpan]
      exact Prod.ext rfl hc
    · rw [hv, ← h.order u, S.spanIndex_hostSpan]
      exact ho
  omega

end Unification.OmegaNetworks.Assembly.Terminal.Inner
end

/-! Matching full padded chunks is exactly the internal-wire condition. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {t V : ℕ}

def segment (i : Data S r t) : S.Span := (i.1.val, i.2.1)

def mate (ok : S.Proper r) (i : Data S r t) : Data S r t :=
  let u := partner S r (segment i)
  (⟨u.1, partner_live _ _ ok _ i.1.property⟩, u.2, i.2.2)

theorem data_ext {a b : Data S r t} (hs : segment a = segment b) (hi : a.2.2 = b.2.2) : a = b :=
  Prod.ext (Subtype.ext (congrArg Prod.fst hs)) (Prod.ext (congrArg Prod.snd hs) hi)

theorem mate_inv (ok : S.Proper r) : Function.Involutive (mate (t := t) ok) :=
  fun i => data_ext (partner_inv S r ok (segment i)) rfl

variable (h : Fits S r V t) (ok : S.Proper r)

theorem mate_join (i j : S.Pin r) (e : S.Joins r i j) : mate ok (pin S r h i) = pin S r h j :=
  data_ext (partner_edge S r e.1 (Nat.zero_lt_of_lt i.2.isLt)) (Fin.ext e.2)

theorem mate_iff (a : S.Pin r → Bool) :
    (∀ i, store S r h a (slot S r h i) = store S r h a (slot S r h (mate ok i))) ↔
      ∀ i j, S.Joins r i j → a i = a j := by
  constructor
  · intro eq i j he
    have e := eq (pin S r h i)
    rw [mate_join h ok i j he] at e
    exact (read_store S r h a i).symm.trans (e.trans (read_store S r h a j))
  · intro eq i
    by_cases hi : i ∈ Set.range (pin S r h)
    · obtain ⟨p, rfl⟩ := hi
      rcases partner_cases S r p.1 with he|⟨he, _⟩
      · rw [show mate ok (pin S r h p) = pin S r h p from data_ext he rfl]
      · let q : S.Pin r := ⟨partner S r p.1, p.2.cast (partner_width S r ok p.1).symm⟩
        have e : S.Joins r p q := ⟨he, rfl⟩
        rw [mate_join h ok p q e]
        exact (read_store S r h a p).trans ((eq p q e).trans (read_store S r h a q).symm)
    · have le : S.width r (segment i) ≤ i.2.2.val := le_of_not_gt (mt (pin_range S r h i).mpr hi)
      have le' : S.width r (partner S r (segment i)) ≤ i.2.2.val := (partner_width S r ok _).trans_le le
      exact ((padded h a).2 i le).trans ((padded h a).2 (mate ok i) le').symm

end Unification.OmegaNetworks.Assembly.Terminal
end

/-! Turning length declarations into actual addresses in the padded argument bank. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {t V w z : ℕ}

theorem segment_lt (i : Data S r t) : i.2.2.val < chunk S r t (segment i) := by
  rw [chunk, ite_eq_left (show Active S r (segment i).1 from i.1.property)]
  exact i.2.2.isLt

def cell (s : S.Span) (j : ℕ) (hj : j < chunk S r t s) : Data S r t :=
  let hp : Active S r s.1 := by by_contra he; simp [chunk, he] at hj
  (⟨s.1, hp⟩, s.2, ⟨j, by simpa only [chunk, ite_eq_left hp] using hj⟩)

namespace Lengths
variable {a : SpanPlan.Entries S.m w z S.spanRows} (hl : Lengths S r t a)
  (h : Fits S r V t) (hw : height S t < w)
include hl

theorem at_row (v : B S.m) (j : B S.spanRows) :
    (a v j).2.1.val = chunk S r t (S.hostSpan (v, j)) := by
  simpa only [Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan] using hl (S.hostSpan (v, j))

theorem sum (v : B S.m) : (∑ j, (a v j).2.1.val) = (bank S r h).length v := by
  simp_rw [hl.at_row]
  exact chunks_sum h v

include h hw

theorem small (v : B S.m) : (∑ j, (a v j).2.1.val) < 2 ^ w :=
  (hl.sum h v).trans_lt (((bank S r h).longest v).trans_lt (Nat.pow_lt_pow_right (by decide) hw))

theorem total (v : B S.m) : (SpanPlan.total (a v)).val = (bank S r h).length v :=
  (SpanPlan.total_val _ (hl.small h hw v)).trans (hl.sum h v)

theorem offset (s : S.Span) :
    SpanPlan.offset (SpanPlan.offsets (a s.1.1)) (S.spanIndex s) = chunkStart S r t s := by
  change ((SpanPlan.offsets (a s.1.1) (S.spanIndex s)).2.2.2).val = _
  rw [SpanPlan.offset_val _ (hl.small h hw _)]
  simp_rw [hl.at_row]
  rfl

theorem offset_row (v : B S.m) (j : B S.spanRows) :
    SpanPlan.offset ((SpanPlan.offsets ∘ a) v) j = chunkStart S r t (S.hostSpan (v, j)) := by
  simpa only [Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan, Function.comp_apply] using
    hl.offset h hw (S.hostSpan (v, j))

theorem covers : SpanPlan.Covers (bank S r h) (SpanPlan.offsets ∘ a) := by
  intro v j hj
  obtain ⟨i, hi⟩ := (index S r h).surjective ⟨v, j, hj⟩
  have hv : (segment i).1.1 = v := congrArg Sigma.fst hi
  have ho : (index S r h i).2.val = j := congrArg (fun b => b.2.val) hi
  rw [← hv]
  refine ⟨S.spanIndex (segment i), i.2.2.val, ?_, ?_⟩
  · exact (segment_lt i).trans_eq (hl _).symm
  · rw [Function.comp_apply, hl.offset h hw]
    exact (index_val h i).symm.trans ho

theorem side (place : B (S.m + z) ≃ B S.m × B z) (hu : ∀ v, SpanPlan.Unique (SpanPlan.offsets (a v))) :
    SpanPlan.Side (bank S r h) le_rfl place.toEmbedding (SpanPlan.offsets ∘ a) := by
  let length (v : B S.m) (i : B S.spanRows) := (a v i).2.1.val
  have address (v i) : SpanPlan.offset ((SpanPlan.offsets ∘ a) v) i = Routing.offset (length v) Fin.val i :=
    SpanPlan.offset_val _ (hl.small h hw v) i
  refine ⟨?_, hu, ?_, ?_, ?_⟩
  · intro v c
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_lt (hl.small h hw v)
  · intro v i hi
    rw [address, ← hl.sum h v]
    change Routing.offset (length v) Fin.val i + length v i ≤ ∑ k, length v k
    have hp : 0 < length v i := hi
    have lt := (Routing.offsetIndex (length v) Fin.val ⟨i, _, Nat.sub_lt hp Nat.one_pos⟩).isLt
    change Routing.offset (length v) Fin.val i + (length v i - 1) < _ at lt
    omega
  · intro v i j k l hk hl' he
    rw [address, address] at he
    let order := Routing.pack (length v) Fin.val (fun _ _ _ _ eq => Fin.ext eq)
    have eq : order ⟨i, k, hk⟩ = order ⟨j, l, hl'⟩ := Fin.ext he
    exact congrArg Sigma.fst (order.injective eq)
  · intro v j _
    exact ⟨place.symm (v, (a v j).1), congrArg Prod.fst (place.apply_symm_apply _),
      congrArg Prod.snd (place.apply_symm_apply _)⟩

end Lengths
end Unification.OmegaNetworks.Assembly.Terminal
end

/-! Each physical transmission carries one padded bit to its partner. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Inner
open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {t V w z : ℕ}
  {peer : B (S.m + z) → B (S.m + z)} {send take : SpanPlan.Entries S.m w z S.spanRows}
  (h : Inner S r t peer send take) (ok : S.Proper r) (fit : Fits S r V t) (hw : height S t < w)

def traffic : Payload.Traffic (bank S r fit) (bank S r fit) (2 ^ z) :=
  SpanPlan.traffic (h.lengths.side fit hw (src S z) (h.source_unique ok))
    (h.target_lengths.side fit hw h.dst h.target_unique) (h.matched ok)
    (h.target_lengths.covers fit hw)

theorem valid : Payload.Script.Valid (h.traffic ok fit hw) le_rfl (SpanPlan.emit peer (send, take)) := by
  refine SpanPlan.valid _ _ _ _ _ _ _ (h.lengths.total fit hw) (h.target_lengths.total fit hw) ?_
  intro e _
  change peer ((src S z).symm (src S z e)) = (src S z).symm (src S z (peer e))
  simp

private theorem eq_bit {m V k : ℕ} (P : Payload m V k) {a b : P.Bit}
    (he : a.1 = b.1) (hb : a.2.val = b.2.val) : a = b :=
  Sigma.ext he ((Fin.heq_ext_iff (congrArg _ he)).mpr hb)

theorem carries_bit (e : B (S.m + z)) (i : Fin ((h.traffic ok fit hw).length e)) :
    ∃ a : Data S r t, (h.traffic ok fit hw).source e i = index S r fit a ∧
      (h.traffic ok fit hw).target e i = index S r fit (mate ok a) := by
  obtain ⟨u, v, j, q, hj, hs, hd⟩ := SpanPlan.transmission
    (h.lengths.side fit hw (src S z) (h.source_unique ok))
    (h.target_lengths.side fit hw h.dst h.target_unique) (h.matched ok)
    (h.target_lengths.covers fit hw) e i
  let s := S.hostSpan ((src S z e).1, u)
  let a := cell s j (hj.trans_eq (h.lengths.at_row _ _))
  have he : partner S r s = S.hostSpan ((h.dst e).1, v) := h.is_pair q
  refine ⟨a, ?_, ?_⟩
  · have hi := index_val fit a
    change _ = chunkStart S r t s + j at hi
    rw [h.lengths.offset_row fit hw] at hs
    exact eq_bit (bank S r fit) rfl (hs.trans hi.symm)
  · have hv : (h.dst e).1 = (index S r fit (mate ok a)).1 :=
      (congrArg (fun t : S.Span => t.1.1) he).symm
    have hi := index_val fit (mate ok a)
    change _ = chunkStart S r t (partner S r s) + j at hi
    rw [he] at hi
    rw [h.target_lengths.offset_row fit hw] at hd
    exact eq_bit (bank S r fit) hv (hd.trans hi.symm)

local notation "P" => PeerLayout.S S.m V (height S t) S.m V (height S t) (2 ^ z)
local notation "C" => Payload.Script.decode le_rfl (SpanPlan.emit peer (send, take))

include h hw in
theorem carries (a : Tape S V t) :
    (P).Carries C a a ↔ outerZero fit a ∧ ∀ i, a (slot S r fit i) = a (slot S r fit (mate ok i)) := by
  let M := h.traffic ok fit hw
  rw [(h.valid ok fit hw).carries]
  change M.links.Matches a a ↔ _
  unfold Bank.Links.Matches
  simp only [show ∀ i, M.links.pad i = true ↔ i ∉ Set.range (bank S r fit).wire from
    fun _ => decide_eq_true_iff]
  apply and_congr_right
  intro _
  change (∀ e j, a ((bank S r fit).wire (M.source e j)) = a ((bank S r fit).wire (M.target e j))) ↔ _
  constructor
  · intro eq i
    obtain ⟨e, j, hj⟩ := M.covers (index S r fit (mate ok i))
    change M.target e j = _ at hj
    obtain ⟨b, hb, hb'⟩ := h.carries_bit ok fit hw e j
    have eq' := eq e j
    rw [hb, hb'] at eq'
    have he : b = i := (mate_inv ok).injective ((index S r fit).injective (hb'.symm.trans hj))
    rwa [he] at eq'
  · intro eq e j
    obtain ⟨i, hi, hi'⟩ := h.carries_bit ok fit hw e j
    rw [hi, hi']
    exact eq i

include h hw ok in
theorem carries_store (a : S.Pin r → Bool) :
    (P).Carries C (store S r fit a) (store S r fit a) ↔ ∀ i j, S.Joins r i j → a i = a j := by
  rw [h.carries ok fit hw, and_iff_right (padded fit a).1, mate_iff]

end Unification.OmegaNetworks.Assembly.Terminal.Inner
end

/-! # Projecting the terminal assignment to its exterior payload -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Outer
open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj}
  {V t V' k' w z : ℕ} (h : Fits S r V t) (hx : S.Fits r V' k')

private def fromBank (i : (S.payload r hx).Bit) :=
  place S r h ((S.index r hx).symm i).val

private theorem from_host (i : (S.payload r hx).Bit) : (fromBank h hx i).1 = i.1 := by
  obtain ⟨i, rfl⟩ := (S.index r hx).surjective i
  rw [fromBank, Equiv.symm_apply_apply]
  rfl

private def send (v : B S.m) : Fin (S.load r v) ↪ Fin ((bank S r h).length v) where
  toFun i := ⟨(fromBank h hx ⟨v, i⟩).2.val, by
    have := (fromBank h hx ⟨v, i⟩).2.isLt
    exact this.trans_eq (congrArg _ (from_host h hx ⟨v, i⟩))⟩
  inj' i j he := by
    have eq : fromBank h hx ⟨v, i⟩ = fromBank h hx ⟨v, j⟩ := by
      have e := (from_host h hx ⟨v, i⟩).trans (from_host h hx ⟨v, j⟩).symm
      exact Sigma.ext e ((Fin.heq_ext_iff (congrArg _ e)).mpr (congrArg Fin.val he))
    have hv := (S.index r hx).symm.injective (Subtype.ext ((place S r h).injective eq))
    exact eq_of_heq (Sigma.mk.inj hv).2

private def post (m : ℕ) : B m ↪ B m × Fin 1 :=
  ⟨fun v => (v, 0), fun _ _ he => congrArg Prod.fst he⟩

private def traffic : Payload.Traffic (bank S r h) (S.payload r hx) 1 where
  E := B S.m
  src := post _
  dst := post _
  length := S.load r
  send := send h hx
  get _ := .refl _
  disjoint_send i j a b he hv := by
    change i = j at he
    subst j
    exact ⟨rfl, congrArg Fin.val ((send h hx i).injective (Fin.ext hv))⟩
  disjoint_get _ _ _ _ he hv := ⟨he, hv⟩
  covers i := ⟨i.1, i.2, rfl⟩

private theorem transfer (v : B S.m) (i : Fin (S.load r v)) :
    fromBank h hx ((traffic h hx).target v i) = (traffic h hx).source v i :=
  Sigma.ext (from_host h hx ⟨v, i⟩)
    ((Fin.heq_ext_iff (congrArg _ (from_host h hx ⟨v, i⟩))).mpr rfl)

private theorem matches_named (v : S.Pin r → Bool) (x : S.exposed r → Bool) :
    (traffic h hx).links.Matches (store S r h v) (S.store r hx x) ↔ ∀ i, v i.val = x i := by
  unfold store
  rw [(traffic h hx).matches_iff _ (transfer h hx)]
  have eq : Function.extend (place S r h) v (fun _ => false) ∘ fromBank h hx =
      (fun i : S.exposed r => v i.val) ∘ (S.index r hx).symm := by
    funext i
    exact (place S r h).injective.extend_apply _ _ _
  rw [eq]
  change S.store r hx x = S.store r hx _ ↔ _
  constructor
  · intro he i
    simpa using congrFun he.symm (S.wire r hx i)
  · intro he; rw [funext he]

variable (a : SpanPlan.Entries S.m w z S.spanRows) (b : SpanPlan.Entries S.m w 0 S.spanRows)
  (hw : height S t < w) (hw' : k' < w)
  (ha : Lengths S r t a) (hb : ∀ i j, (b i j).2.1.val = S.extent r i j)
  (ho : ∀ i j, (b i j).2.2 = j)
include hw hw' ha hb ho

private theorem valid : Payload.Script.Valid (traffic h hx) le_rfl (script (a, b)) := by
  let l := fun i => outgoing (a i) (b i)
  let u := SpanPlan.offsets ∘ b
  have hl : Aligned S r l := ⟨hb, ho⟩
  have hu : Aligned S r u := ⟨hb, ho⟩
  have total (v : B S.m) : (SpanPlan.total (b v)).val = S.load r v := by
    rw [SpanPlan.total_val _ (hu.small hx hw' v)]
    simp only [hb, S.load_eq]
  have src (i : S.exposed r) :
      Payload.Script.At (SpanPlan.pack (l (S.owner r i))).2 0 (S.index r hx i).2.val
        (place S r h i.val).2.val := by
    have H := hl.at_bit hx hw' i
    change Payload.Script.At _ _ _
      (SpanPlan.offset (SpanPlan.offsets (a i.val.1.1.1)) (S.spanIndex i.val.1) + i.val.2.val) at H
    rw [ha.offset h hw i.val.1] at H
    change Payload.Script.At _ _ _ (index S r h (pin S r h i.val)).2.val
    rw [index_val]
    exact H
  have dst (i : S.exposed r) : Payload.Script.At (SpanPlan.pack (u (S.owner r i))).2 0
      (S.index r hx i).2.val (S.index r hx i).2.val := by
    have he : SpanPlan.offset (u (S.owner r i)) (S.spanIndex i.val.1) =
        S.start r (S.owner r i) (S.spanIndex i.val.1) := by
      refine (SpanPlan.offset_val _ (hu.small hx hw' _) _).trans ?_
      simp only [hb, Scheme.start]
    have hh := hu.at_bit hx hw' i
    dsimp only at hh
    rwa [he, ← S.index_val r hx i] at hh
  refine ⟨?_, fun i => SpanPlan.bounds (l i) (hl.fits hx hw' _) (hl.unique _),
    fun i => SpanPlan.bounds (u i) (hu.fits hx hw' _) (hu.unique _), ?_, ?_⟩
  · exact ⟨ha.total h hw, total, hl.length hx hw', hu.length hx hw',
      fun i j _ => ⟨i, rfl, (zero j).symm⟩, fun i j _ => ⟨i, rfl, (zero j).symm⟩, fun _ _ => rfl⟩
  · intro v j
    let i := (S.index r hx).symm ⟨v, j⟩
    have hi : S.index r hx i = ⟨v, j⟩ := (S.index r hx).apply_symm_apply _
    have hv : S.owner r i = v := congrArg Sigma.fst hi
    have he := src i
    rw [hi, hv] at he
    exact he
  · intro v j
    let i := (S.index r hx).symm ⟨v, j⟩
    have hi : S.index r hx i = ⟨v, j⟩ := (S.index r hx).apply_symm_apply _
    have hv : S.owner r i = v := congrArg Sigma.fst hi
    have he := dst i
    rw [hi, hv] at he
    exact he

/-- The one-port script reads only exterior bits from the padded
argument bank, in the order of the original exterior payload. -/
theorem correct (v : S.Pin r → Bool) (x : S.exposed r → Bool) :
    (PeerLayout.S S.m V (height S t) S.m V' k' 1).Carries
      (Payload.Script.decode le_rfl (script (a, b))) (store S r h v) (S.store r hx x) ↔
      ∀ i, v i.val = x i :=
  ((valid h hx a b hw hw' ha hb ho).carries _ _).trans (matches_named h hx v x)

end Unification.OmegaNetworks.Assembly.Terminal.Outer
end

/-! # Span records for the two terminal transfers -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring
open scoped Classical
variable {F : Type} (S : Scheme F) (r : S.format.obj)

def path (s : S.Span) : Option (B S.d) :=
  if (partner S r s).1.1 = s.1.1 then none else ((S.pattern r s.1).peer s.1.2.2 s.2).map Prod.fst

private theorem path_link {s q : S.Span} (h : partner S r s = q) (ne : s.1.1 ≠ q.1.1) :
    ∃ i, path S r s = some i ∧ (r s.1.1).1 i = q.1.1 := by
  rcases partner_cases S r s with e|⟨a, _⟩
  · exact (ne (congrArg (fun p => p.1.1) (e.symm.trans h))).elim
  rw [h, Scheme.peer] at a
  cases b : (S.pattern r s.1).peer s.1.2.2 s.2 with
  | none => simp [b] at a
  | some v =>
    rw [b, Option.map_some, Option.some.injEq] at a
    exact ⟨v.1, by simp only [path, h, ite_eq_right ne.symm, b, Option.map_some], congrArg (fun p => p.1.1) a⟩

private theorem route (proper : S.Proper r) (hr : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r) (s : S.Span) :
    perm S r (contact S s.1.1 (path S r s)) =
      contact S (partner S r s).1.1 (path S r (partner S r s)) := by
  have inv := partner_inv S r proper s
  by_cases he : s.1.1 = (partner S r s).1.1
  · simp only [path, inv, ← he, ite_true, perm_self]
  · obtain ⟨i, hi, hi'⟩ := path_link S r rfl he
    obtain ⟨j, hj, hj'⟩ := path_link S r inv (Ne.symm he)
    rw [hi, hj]
    exact perm_link S r hr _ _ _ _ he hi' hj'

abbrev flanks (w : ℕ) := SpanPlan.Entries S.m w (S.d + 1) S.spanRows

def send (S : Scheme F) (t w : ℕ) (r : S.format.obj) : flanks S w := fun i j =>
  let s := S.hostSpan (i, j)
  (hop (path S r s), Fin.ofNat _ (chunk S r t s), S.spanIndex (partner S r s))

def take (S : Scheme F) (t w : ℕ) (r : S.format.obj) : flanks S w := fun i j =>
  let s := S.hostSpan (i, j)
  (hop (path S r s), Fin.ofNat _ (chunk S r t s), j)

def outer (S : Scheme F) (w : ℕ) (r : S.format.obj) : SpanPlan.Entries S.m w 0 S.spanRows :=
  fun i j => (0, Fin.ofNat _ (S.extent r i j), j)

theorem inner_plan (proper : S.Proper r) (hr : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r)
    {t w : ℕ} (ht : t < w) : Inner S r t (perm S r) (send S t w r) (take S t w r) where
  bij := (perm_involutive S r hr).bijective
  lengths s := by
    simp only [send, Scheme.hostSpan_spanIndex]
    have le : chunk S r t s ≤ 2 ^ t := by unfold chunk; split <;> simp
    exact Nat.mod_eq_of_lt (le.trans_lt (Nat.pow_lt_pow_right (by decide) ht))
  paired s := by simp only [send, take, Scheme.hostSpan_spanIndex]
  order _ := rfl
  contacts s _ := by
    simp only [endpoint, send, take, Scheme.hostSpan_spanIndex]
    exact route S r proper hr s

theorem outer_length {V t w : ℕ} (h : Fits S r V t) (ht : t < w) (i : B S.m) (j : B S.spanRows) :
    (outer S w r i j).2.1.val = S.extent r i j := by
  have he : S.extent r i j ≤ 2 ^ t := by
    dsimp only [Scheme.extent]
    split
    · exact h.width _
    · exact Nat.zero_le _
  exact Nat.mod_eq_of_lt (he.trans_lt (Nat.pow_lt_pow_right (by decide) ht))

end Unification.OmegaNetworks.Assembly.Terminal
end

/-! # Terminal commands and station headers -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal

variable {F : Type} (S : Scheme F) (V t w : ℕ)

def orders (r : S.format.obj) : (instruction S V t (S.d + 1) w S.spanRows).obj :=
  ((SpanPlan.emit (perm S r) (send S t w r, take S t w r),
    Outer.script (send S t w r, outer S w r)), Header.eval S V t r)

end Unification.OmegaNetworks.Assembly.Terminal
end

/-!
# Preparing a terminal lane

The local table reads the short block label, lane index, and flags
indicating which neighbors are aliases of the same host.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Prepare
open Coloring
open scoped Classical
variable {F : Type} (S : Scheme F) (t w : ℕ)

abbrev key := Format.pair (.addr S.spanRows) (.pair (.addr S.ℓ) (.vec S.d .bit))
abbrev answer := Format.pair (SpanPlan.header w (S.d + 1) S.spanRows)
    (.pair (SpanPlan.header w (S.d + 1) S.spanRows) (SpanPlan.header w 0 S.spanRows))

def get (r : S.format.obj) (b : (Flags S).obj) (s : S.Span) : (key S).obj :=
  (S.spanIndex s, (r s.1.1).2 s.1.2.1, b s.1.1)

def read (x : (key S).obj) : (answer S w).obj :=
  let s := S.hostSpan (0, x.1)
  let p := S.decode x.2.1
  let v := s.1.2.2
  let L := p.width v s.2
  let R := p.peer v s.2
  let A := if L = 0 then none else R
  let c := hop (A.bind fun i => if x.2.2 i.1 then none else some i.1)
  let j := A.elim x.1 fun i => S.spanIndex ((0, s.1.2.1, i.2.1), i.2.2)
  let n := Fin.ofNat (2 ^ w) (if Nonempty (Σ i, Fin (p.width v i)) then 2 ^ t else 0)
  ((c, n, j), (c, n, x.1), (0, Fin.ofNat _ (if R = none then L else 0), x.1))

theorem read_get (r : S.format.obj) (s : S.Span) :
    read S t w (get S r (flags S r) s) =
    (send S t w r s.1.1 (S.spanIndex s), take S t w r s.1.1 (S.spanIndex s),
      outer S w r s.1.1 (S.spanIndex s)) := by
  have he : S.hostSpan (0, S.spanIndex s) = ((0, s.1.2), s.2) := by
    exact S.hostSpan_spanIndex ((0, s.1.2), s.2)
  let R := (S.pattern r s.1).peer s.1.2.2 s.2
  let A := if S.width r s = 0 then none else R
  have hp : (A.bind fun i => if flags S r s.1.1 i.1 then none else some i.1) = path S r s := by
    unfold path partner
    by_cases h : S.width r s = 0
    · simp [A, h]
    unfold Scheme.peer
    simp only [A, R, h, ite_false]
    cases (S.pattern r s.1).peer s.1.2.2 s.2 <;> simp [flags]
  have hj : (A.elim (S.spanIndex s) fun i => S.spanIndex ((0, s.1.2.1, i.2.1), i.2.2)) =
      S.spanIndex (partner S r s) := by
    unfold partner
    by_cases h : S.width r s = 0
    · simp [A, h]
    unfold Scheme.peer
    simp only [A, R, h, ite_false]
    cases (S.pattern r s.1).peer s.1.2.2 s.2 <;> rfl
  have hR : R = none ↔ S.peer r s = none := by simp [R, Scheme.peer]
  simp only [read, get, he, send, take, outer, Scheme.extent, Scheme.hostSpan_spanIndex]
  simp only [← hp, ← hj, ← hR]
  rfl

end Unification.OmegaNetworks.Assembly.Terminal.Prepare
end

/-! # Parallel span instructions from one shared lookup table -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Prepare
open Coloring
open scoped Classical
variable {F : Type} [Field F] (S : Scheme F) (t w : ℕ)

abbrev permFmt := Perm (S.m + (S.d + 1))
abbrev nav := (permFmt S).pair (Flags S)
abbrev input := S.format.pair (nav S)
abbrev grid (A : Format) := (permFmt S).pair (.vec S.m (.vec S.spanRows A))
abbrev source := grid S (key S)
abbrev target := grid S (answer S w)

def query (x : (input S).obj) : (source S).obj :=
  (x.2.1, fun i j => get S x.1 x.2.2 (S.hostSpan (i, j)))

def plan (r : S.format.obj) : (target S w).obj :=
  (perm S r, fun i j => (send S t w r i j, take S t w r i j, outer S w r i j))

def arity := (key S).width + (answer S w).width

def label : Table F := lookup F (key S) (answer S w) (fun x y => @ite F (read S t w x = y) (Classical.propDecidable _) 1 0)

def cost (n : ℕ) :=
  4 * (5 * S.format.width + S.format.width + n + ((input S).width + 34 * (source S).width)) +
    (4 * (permFmt S).width + 2 ^ S.m * (2 ^ S.spanRows * (1 + (key S).width + (answer S w).width)))

private theorem query_net : Circuit F (input S) (source S) (query S)
    ((input S).width + 34 * (source S).width) := by
  apply Window.Tile.project_const
  rintro (i | ⟨i, j, k|k|k⟩)
  · exact .inl ⟨.inr (.inl i), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr S.spanRows).code (S.spanIndex (S.hostSpan (i, j))) k, fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr ((S.hostSpan (i, j)).1.2.1, k)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (i, k)), fun _ => rfl⟩

theorem realize {u n : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (ha : arity S w ≤ u) (hl : label S t w ∈ L)
    (hn : Circuit F S.format (nav S) (fun r => (perm S r, flags S r)) n) :
    Map F u L S.format (target S w) (plan S t w) (cost S w n) := by
  have a := ((Circuit.id F S.format).pair hn).comp (query_net S)
  have b : Map F u L (key S) (answer S w) (read S t w) (1 + (key S).width + (answer S w).width) :=
    Kernel.lookup ha hl
  have c := (Map.circuit (L:=L) hu (Circuit.id F (permFmt S))).par
    (Map.vec _ fun _ : B S.m => Map.vec _ fun _ : B S.spanRows => b)
  have h := (Map.circuit hu a).comp c
  have e : (fun r => (perm S r, fun i j => read S t w (get S r (flags S r) (S.hostSpan (i, j))))) =
      plan S t w := by
    funext r
    refine Prod.ext rfl ?_
    funext i j
    simpa only [plan, Scheme.spanIndex_hostSpan, Scheme.hostSpan_owner] using read_get S t w r (S.hostSpan (i, j))
  rw [← e]
  exact h

end Unification.OmegaNetworks.Assembly.Terminal.Prepare
end

/-! # The three shared terminal lookup tables -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring
open scoped Classical
variable {F : Type} [Field F] (S : Scheme F) (t w : ℕ)

def labels : Finset (Table F) := {Dictionary.label S t, Header.label S, Prepare.label S t w}

theorem labels_card : (labels S t w).card ≤ 3 := by
  unfold labels
  have := Finset.card_insert_le (Header.label S) {Prepare.label S t w}
  have := Finset.card_insert_le (Dictionary.label S t) {Header.label S, Prepare.label S t w}
  simp only [Finset.card_singleton] at *
  omega

def arity := Dictionary.arity S t + Header.arity S + Prepare.arity S w

theorem arity_le (i : Rates.Size) : arity i.S i.t i.w ≤ 2 ^ (i.S.e + i.t) + 64 * i.T := by
  simp only [arity, Dictionary.arity, Dictionary.header, Header.arity, Header.key, Prepare.arity,
    Prepare.key, Prepare.answer, SpanPlan.header]
  repeat' rw [Format.width_pair]
  rw [Format.width_vec, Format.width_bit, mul_one]
  repeat' rw [Format.width_addr]
  unfold Scheme.spanRows Rates.Size.w Rates.Size.T Rates.Size.B Rates.Size.k height
  have := Nat.lt_two_pow_self (n := i.S.d)
  omega

end Unification.OmegaNetworks.Assembly.Terminal
end

/-! # Compiling both transfer scripts in parallel -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Prepare
open Coloring
variable {F : Type} (S : Scheme F) (t w : ℕ)
local notation "m" => S.m
local notation "z" => S.d + 1
local notation "n" => S.spanRows

abbrev both := (Emit.source m z w n).pair (Outer.input m z w n)
abbrev commands := (Payload.Script m m z w n).pair (Payload.Script m m 0 w n)

def separate (x : (target S w).obj) : (both S w).obj :=
  let a := fun i j => (x.2 i j).1
  ((x.1, a, fun i j => (x.2 i j).2.1), (a, fun i j => (x.2 i j).2.2))

def programs (r : S.format.obj) : (commands S w).obj :=
  (SpanPlan.emit (perm S r) (send S t w r, take S t w r), Outer.script (send S t w r, outer S w r))

def spending (c : ℕ) := cost S w c +
  4 * ((target S w).width + 2 * (both S w).width + (Emit.cost m z w n + Outer.cost m z w n))

variable [Field F]

private theorem divide : Circuit F (target S w) (both S w) (separate S w)
    ((target S w).width + 2 * (both S w).width) := by
  let e : (both S w).pins → (target S w).pins
    | .inl (.inl i) => .inl i
    | .inl (.inr (.inl (i, j, k))) => .inr (i, j, .inl k)
    | .inl (.inr (.inr (i, j, k))) => .inr (i, j, .inr (.inl k))
    | .inr (.inl (i, j, k)) => .inr (i, j, .inl k)
    | .inr (.inr (i, j, k)) => .inr (i, j, .inr (.inr k))
  exact Circuit.project e (by rintro _ ((i|i|i)|i|i) <;> rfl)

theorem scripts {u c : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (ha : arity S w ≤ u) (hl : label S t w ∈ L)
    (hn : Circuit F S.format (nav S) (fun r => (perm S r, flags S r)) c) :
    Map F u L S.format (commands S w) (programs S t w) (spending S w c) := by
  have send := (Emit.circuit m z w n F).par (Outer.circuit F m z w n)
  exact (realize S t w hu ha hl hn).comp (Map.circuit hu ((divide S w).comp send))

end Unification.OmegaNetworks.Assembly.Terminal.Prepare
end

/-! # Computing all the terminal instructions from the common records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring
open scoped Classical
variable (i : Rates.Size)

def orderCost := 20 * i.S.format.width + Prepare.spending i.S i.w (linkCost i.S) + i.header

theorem generate (hm : 1 ≤ i.S.m) (hi : i.S.m ≤ i.W.w) {u : ℕ} {L : Set (Table i.F)}
    (hu : 3 ≤ u) (ha : arity i.S i.t i.w ≤ u) (hl : (↑(labels i.S i.t i.w) : Set _) ⊆ L) :
    Map i.F u L i.S.format (instruction i.S i.V i.t i.p i.w i.n)
      (orders i.S i.V i.t i.w) (orderCost i) := by
  have hs : Prepare.arity i.S i.w ≤ u := by unfold arity at ha; omega
  have hh : Header.arity i.S ≤ u := by unfold arity at ha; omega
  obtain ⟨c, hc, tag⟩ := i.W.tag i.S.m i.v hm hi (Nat.le_add_left ..)
  have e : Header.cost i.S i.V i.t i.v c ≤ i.header := by
    unfold Rates.Size.header Rates.Size.c Header.cost Redistribute.cost
    gcongr
  have h₁ := Prepare.scripts i.S i.t i.w hu hs (hl (by simp [labels])) (links_net i.S)
  have h₂ := (Header.realize (V:=i.V) (t:=i.t) hu hh (hl (by simp [labels])) tag
    (Nat.le_add_right ..)).mono e
  exact Map.pair hu h₁ h₂

end Unification.OmegaNetworks.Assembly.Terminal
end
