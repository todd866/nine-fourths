-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceCorrespondence

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Expanding relative reset headers

An address bit is either copied from the local suffix or selected
from the parent and its neighbors. Test each possible hop in
parallel. The cost per child is linear in the parent address width.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Child
open Coloring Install
open scoped Classical

/-- Test a disjunction of conjunctions, each test depending on at
most one input bit. -/
private theorem any_all (F I J U V : Type) [Field F] [Fintype I] [Fintype J]
    [Fintype U] [Fintype V] (bad : (I → Bool) → (J × U) × V → Bool)
    (h : Depends bad 1) :
    BNet F (fun x j => decide (∃ u, ∀ v, bad x ((j, u), v) = false))
      (Fintype.card I + Fintype.card J * (1 + 40 * Fintype.card U * (Fintype.card V + 1))) := by
  have reject := (h.bnet F).comp ((BNet.any F V).copies (J × U))
  have neg : Depends (fun (x : (J × U) × Unit → Bool) (p : J × U) => !(x (p, ()))) 1 := by
    intro p
    exact ⟨{(p, ())}, by simp, fun _ _ e => congrArg Bool.not (e _ (by simp))⟩
  have accept := (reject.comp (neg.bnet F)).comp ((BNet.any F U).copies J)
  have net := accept.rename (.refl I) (Equiv.prodUnique J Unit)
  convert net.mono (n := Fintype.card I +
    Fintype.card J * (1 + 40 * Fintype.card U * (Fintype.card V + 1))) ?_ using 1
  · funext x j
    apply Bool.eq_iff_iff.mpr
    simp [Function.comp_def]
    exact decide_eq_true_iff.symm
  · simp only [localCost, Fintype.card_prod, Fintype.card_unit]
    ring_nf
    omega

/-- The key bits are projections and each candidate value is a projection
or a constant. -/
private def Selects (A : Format) (n : ℕ) (f : A.obj → Bool) : Prop :=
  ∃ (key : A.obj → B n) (kn : slots (word n) → A.pins)
    (val : B n → A.pins ⊕ Bool),
    (∀ x i, (Format.addr n).code (key x) i = A.code x (kn i)) ∧
    ∀ x, f x = Sum.elim (A.code x) id (val (key x))

private theorem select_net (F : Type) [Field F] {A D : Format} {n : ℕ}
    {f : A.obj → D.obj} (H : ∀ j, Selects A n (fun x => D.code (f x) j)) :
    Circuit F A D f (A.width + D.width * (1 + 40 * 2 ^ n * (n + 2))) := by
  choose key kn val hk hv using H
  let bad (x : A.pins → Bool) (p : (D.pins × B n) × Option (slots (word n))) :=
    let j := p.1.1
    let u := p.1.2
    match p.2 with
    | none => !(Sum.elim x id (val j u))
    | some i => decide (x (kn j i) ≠ (Format.addr n).code u i)
  have hd : Depends bad 1 := by
    rintro ⟨⟨j, u⟩, _|i⟩
    · cases he : val j u with
      | inl v => exact ⟨{v}, by simp, fun x y h => by simp [bad, he, h v (by simp)]⟩
      | inr b => exact ⟨∅, by simp, fun _ _ _ => by simp [bad, he]⟩
    · exact ⟨{kn j i}, by simp, fun x y h => by simp [bad, h (kn j i) (by simp)]⟩
  have net := any_all F _ _ _ _ bad hd
  have valid (x : A.obj) (j) (u) :
      (∀ i, bad (A.code x) ((j, u), i) = false) ↔
      key j x = u ∧ Sum.elim (A.code x) id (val j u) = true := by
    constructor
    · intro ht
      refine ⟨(Format.addr n).code.injective (funext fun i => ?_), by simpa [bad] using ht none⟩
      simpa [bad, hk] using ht (some i)
    · rintro ⟨rfl, ht⟩ (_ | i)
      · simp [bad, ht]
      · simp [bad, hk]
  unfold Circuit
  convert net using 1
  · funext x j
    obtain ⟨v, rfl⟩ := A.code.surjective x
    apply Bool.eq_iff_iff.mpr
    simp [Function.comp_def, valid, hv]
  · simp [Format.width, B, Nat.add_assoc]

private theorem build_selects (m d k l : ℕ) (t : (Graph (m + k) l).pins) :
    Selects (Input m d k l) (d + 1) (fun x => (Graph (m + k) l).code (build m d k l x) t) := by
  let I := Input m d k l
  let hop (i : B (m + k)) (j : B l) (x : I.obj) := ((x.2 i).2 j).2.1
  have useHop {g : I.obj → Bool} (i : B (m + k)) (j : B l)
      (v : B (d + 1) → I.pins ⊕ Bool) (he : ∀ x, g x = Sum.elim (I.code x) id (v (hop i j x))) :
      Selects I (d + 1) g :=
    ⟨hop i j, fun t => .inr (i, .inr (j, .inr (.inl t))), v, fun _ _ => rfl, he⟩
  rcases t with ⟨i, j, z⟩ | ⟨i, z|⟨j, z⟩⟩
  · let parent := (Match.rowIndex m k i).1
    obtain ⟨q, hq⟩ := Match.append_pin m k z
    rcases q with q | q
    · let v (a : B (d + 1)) : I.pins ⊕ Bool :=
        if he : a.val < 2 ^ d then .inl (.inl (parent, ⟨a.val, he⟩, q))
        else .inr ((Format.addr m).code parent q)
      refine useHop i j v fun x => ?_
      refine (hq (follow x.1 parent (hop i j x)) ((x.2 i).2 j).2.2).trans ?_
      simp only [Sum.elim_inl, follow, v]
      split <;> rfl
    · refine useHop i j (fun _ => .inl (.inr (i, .inr (j, .inr (.inr q))))) fun x => ?_
      exact hq (follow x.1 parent (hop i j x)) ((x.2 i).2 j).2.2
  · exact useHop i 0 (fun _ => .inl (.inr (i, .inl z))) fun _ => rfl
  · exact useHop i j (fun _ => .inl (.inr (i, .inr (j, .inl z)))) fun _ => rfl

def buildCost (m d k l : ℕ) := 1000 * 2 ^ (m + k + l + d) * (2 + d) * (4 + k + m)

theorem build_net (F : Type) [Field F] (m d k l : ℕ) :
    Circuit F (Input m d k l) (Graph (m + k) l) (build m d k l) (buildCost m d k l) := by
  apply (select_net F (build_selects m d k l)).mono
  have h₀ := Nat.pow_le_pow_right (by decide : 0 < 2) (show m + d ≤ m + k + l + d by omega)
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show m + k ≤ m + k + l by omega)
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show m + k + l ≤ m + k + l + d by omega)
  have hi : (Input m d k l).width ≤ 2 ^ (m + k + l + d) * (m + 5 + d + k) := by
    have hu := Nat.mul_le_mul_right m h₀
    have hv := Nat.mul_le_mul_right (5 + d + k) h₂
    simp only [Input, Suffix, Neighborhood.Rows, Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit, Format.width_addr (d + 1)]
    simp only [pow_add] at hu hv h₁ ⊢
    ring_nf at hu hv h₁ ⊢
    omega
  have ho : (Graph (m + k) l).width ≤ 2 ^ (m + k + l) * (4 + m + k) := by
    simp only [Graph, Group.Flags, Neighborhood.Rows, Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit]
    simp only [pow_add] at h₁ ⊢
    ring_nf at h₁ ⊢
    omega
  have hcost : 1 + 40 * 2 ^ (d + 1) * (d + 1 + 2) ≤ 200 * 2 ^ d * (2 + d) := by
    have := Nat.two_pow_pos d
    rw [pow_succ]
    ring_nf
    omega
  refine (Nat.add_le_add hi (Nat.mul_le_mul ho hcost)).trans ?_
  unfold buildCost
  rw [pow_add 2 (m + k + l) d]
  ring_nf
  omega

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Child
end

/-!
# Comparing reset headers without block data

The common child graph only needs the graph masks, base depths
and contact totals. Neither the chosen mixer nor the block records
enter this comparison.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
    {U V : Setup S h u a Δ D Y w B'} {full : Bool}
    (P : U.Reading full) (Q : V.Reading full) (R : Relation U V) (n : ℕ)

structure Preview : Prop where
  widen : ∀ {k j v z}, k ≤ j → R k v z → R j v z
  same : ∀ {v z v' z'}, R n v z → R n v' z' → (v = v' ↔ z = z')
  next : ∀ {k v z}, R k v z → ∀ j, R (k + 1) (U.post.nav v j) (V.post.nav z j)
  margin : U.g = V.g
  flags : ∀ {v z}, R n v z → P.flags v = Q.flags z
  counts : ∀ {v z}, R n v z → P.counts v = Q.counts z
  base : ∀ {v z}, R n v z → U.Z.base v = V.Z.base z

variable {P Q R n}

theorem Look.preview {σ : Cell a} (p : Look P Q σ R n) : Preview P Q R n :=
  ⟨p.widen, p.same, p.next, p.margin, p.flags, p.counts, p.base⟩

namespace Preview

variable (p : Preview P Q R n) {v v' : U.G.V} {z z' : V.G.V} {k : ℕ}
include p

theorem symm : Preview Q P (flip R) n :=
  ⟨fun h r => p.widen h r, fun r s => (p.same r s).symm, fun r j => p.next r j,
   p.margin.symm, fun r => (p.flags r).symm, fun r => (p.counts r).symm, fun r => (p.base r).symm⟩

section
variable (hk : k < n) (hr : R k v z) (ht : R n v' z')
include hk hr ht

theorem reach (j : B S.d) : U.post.nav v j = v' ↔ V.post.nav z j = z' :=
  p.same (p.widen hk (p.next hr j)) ht

theorem labels : U.chart.label v v' = V.chart.label z z' := by
  rw [P.chart, Q.chart]
  exact label_eq (p.same (p.widen hk.le hr) ht) (p.reach hk hr ht)

theorem columns : hops U.post.nav v v' = hops V.post.nav z z' := by
  ext j
  simp only [hops, mem_filter, mem_univ, true_and, p.reach hk hr ht]

theorem links : v' ∈ U.adj full v ↔ z' ∈ V.adj full z := by
  simp only [P.links, Q.links, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

theorem core : v' ∈ U.G.C v ↔ z' ∈ V.G.C z := by
  simp only [P.core, Q.core, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

end

theorem neighbor (hk : k < n) (hr : R k v z) (he : v' ∈ U.G.C v) :
    ∃ z' ∈ V.G.C z, R (k + 1) v' z' := by
  obtain ⟨j, hj, _⟩ := (P.core _ _).mp he
  have ht := hj ▸ p.next hr j
  exact ⟨_, (p.core hk hr (p.widen hk ht)).mp he, ht⟩

theorem maps (hk : k < n) (hr : R k v z) : U.chart.Maps V.chart v z := by
  intro i hi
  obtain ⟨j, hj, he⟩ := p.neighbor hk hr hi
  exact ⟨j, hj, p.labels hk hr (p.widen hk he)⟩

theorem capacity {c : CoreContact U.G.C} {c' : CoreContact V.G.C}
    (hk : k < n) (hr : R k c.val.1 c'.val.1) (ht : R k c.val.2 c'.val.2) :
    U.Z.capacity c = V.Z.capacity c' := by
  have ha := p.widen hk.le hr
  have hb := p.widen hk.le ht
  have hc : (∑ j, U.amount c j) = (∑ j, V.amount c' j) := by
    rw [P.total, Q.total, p.columns hk hr hb, p.counts ha]
  have hd : contactDepth U.Z.base unitEnds c = contactDepth V.Z.base unitEnds c' :=
    congrArg₂ max (p.base ha) (p.base hb)
  change (∑ j, U.amount c j) / 2 ^ (contactDepth U.Z.base unitEnds c) + 1 / U.g =
    (∑ j, V.amount c' j) / 2 ^ (contactDepth V.Z.base unitEnds c') + 1 / V.g
  rw [hc, hd, p.margin]

theorem opposite (hk : k + 1 < n) (hr : R k v z) (c : CoreContact U.G.C)
    (t : Bool) (he : unitEnds c t = v) :
    ∃ c' : CoreContact V.G.C, unitEnds c' t = z ∧
      R (k + 1) (unitEnds c (!t)) (unitEnds c' (!t)) ∧
      Chart.Matches (relBase a U.Z.base) (relBase a V.Z.base) c c' ∧
      U.Z.capacity c = V.Z.capacity c' := by
  have hm : unitEnds c (!t) ∈ U.G.C v := he ▸ Chart.partner_mem U.G.cs c t
  obtain ⟨w, hw, ht⟩ := p.neighbor (by omega) hr hm
  have hv : R (k + 1) (unitEnds c t) z := he.symm ▸ p.widen (by omega) hr
  have base {i j} (r : R (k + 1) i j) : relBase a U.Z.base i = relBase a V.Z.base j :=
    congrArg (· - a) (p.base (p.widen hk.le r))
  cases t
  · let c' : CoreContact V.G.C := ⟨(z, w), hw⟩
    exact ⟨c', rfl, ht, fun b => by cases b <;> first | exact base hv | exact base ht,
      p.capacity (c' := c') hk hv ht⟩
  · let c' : CoreContact V.G.C := ⟨(w, z), V.G.cs _ _ hw⟩
    exact ⟨c', rfl, ht, fun b => by cases b <;> first | exact base ht | exact base hv,
      p.capacity (c' := c') hk ht hv⟩

theorem relative (hk : k + 1 < n) (hr : R k v z) :
    U.chart.Reserves U.Z.capacity V.chart V.Z.capacity (relBase a U.Z.base) (relBase a V.Z.base) v z := by
  intro c t ht
  obtain ⟨c', ht', he, hd, hc⟩ := p.opposite hk hr c t ht
  exact ⟨c', ht', p.labels (by omega) hr (p.widen hk.le he), hd, hc⟩

end Preview
end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Agreement of both ends of the reserved output links -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U : Setup S h u a Δ D Y w B')

private abbrev Contact := Link (relBase a U.Z.base) (unitEnds (C := U.G.C))
private abbrev Place (e : U.Contact) := Fin ⌈U.Z.capacity e.1 * Y / 8⌉₊
private abbrev anchor := outLeaf (relBase a U.Z.base) (unitEnds (C := U.G.C)) (relHi a U.Z.depth)

private def reserved (e : U.Contact) (t : Bool) (i : U.Place e) : Site U.G.V (h - a) × Fin Y :=
  (U.anchor e t, U.plugs _ ⟨⟨(e, t), rfl⟩, i⟩)

private theorem reserved_slot (e : U.Contact) (t : Bool) (i : U.Place e)
    (x : Site U.G.V (h - a)) (hx : U.anchor e t = x) :
    (U.reserved e t i).2 = U.plugs x ⟨⟨(e, t), hx⟩, i⟩ := by subst x; rfl

private theorem peer_unused (x : Site U.G.V (h - a) × Fin Y)
    (hn : ¬∃ e t i, U.reserved e t i = x) : Packing.peer U.plugs x = x := by
  unfold Packing.peer
  exact dite_eq_right (by rintro ⟨⟨⟨e, i⟩, t⟩, he⟩; exact hn ⟨e, t, i, he⟩)

private theorem peer_at (e : U.Contact) (t : Bool) (i : U.Place e) :
    Packing.peer U.plugs (U.reserved e t i) = U.reserved e (!t) i := by
  unfold Packing.peer
  split
  · rename_i he
    have hh := he.choose_spec
    generalize he.choose = p at *
    rcases p with ⟨⟨q, j⟩, b⟩
    change U.reserved q b j = U.reserved e t i at hh
    have hz : U.anchor q b = U.anchor e t := congrArg Prod.fst hh
    have hn : U.plugs _ ⟨⟨(q, b), hz⟩, j⟩ = U.plugs (U.anchor e t) ⟨⟨(e, t), rfl⟩, i⟩ :=
      (U.reserved_slot q b j _ hz).symm.trans (congrArg Prod.snd hh)
    obtain ⟨hk, hi⟩ := Sigma.mk.inj ((U.plugs _).injective hn)
    have hp : (q, b) = (e, t) := congrArg Subtype.val hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    cases eq_of_heq hi
    rfl
  · rename_i hn
    exact (hn ⟨(⟨e, i⟩, t), rfl⟩).elim

/-- Unused terminals stay at home. Used terminals reach core neighbors. -/
theorem peer_host (v : U.G.V) (d : Schedule.Address (h - a)) (i : Fin Y) :
    (Packing.peer U.plugs ((v, d), i)).1.1 ∈ insert v (U.G.C v) := by
  by_cases he : ∃ e t k, U.reserved e t k = ((v, d), i)
  · obtain ⟨e, t, k, hk⟩ := he
    rw [← hk, peer_at]
    have hv : unitEnds e.1 t = v := congrArg (·.1.1) hk
    exact Finset.mem_insert_of_mem (hv ▸ Chart.partner_mem U.G.cs e.1 t)
  · rw [peer_unused U _ he]
    exact Finset.mem_insert_self _ _

variable {U} {V : Setup S h u a Δ D Y w B'} {full : Bool} {P : U.Reading full} {Q : V.Reading full}
    {R : Relation U V} {n k : ℕ} (p : Preview P Q R n) {v : U.G.V} {z : V.G.V}

include p in
private theorem Preview.slot_eq (hk : k + 1 < n) {e : U.Contact} {f : V.Contact}
    (t : Bool) (hr : R k (unitEnds e.1 t) (unitEnds f.1 t))
    (hs : R n (unitEnds e.1 (!t)) (unitEnds f.1 (!t)))
    (hd : (U.anchor e t).2 = (V.anchor f t).2) (ha : Chart.address e = Chart.address f)
    {i : U.Place e} {j : V.Place f} (hi : i.val = j.val) :
    (U.reserved e t i).2 = (V.reserved f t j).2 := by
  let x := (U.anchor e t).2
  have hu : U.anchor e t = (unitEnds e.1 t, x) := rfl
  have hv : V.anchor f t = (unitEnds f.1 t, x) := Prod.ext rfl hd.symm
  rw [U.reserved_slot _ _ _ _ hu, V.reserved_slot _ _ _ _ hv]
  apply Chart.plugs_eq U.chart U.G.cs _ _ V.chart V.G.cs _ _
    (p.relative hk hr) (p.symm.relative hk hr)
  exact Prod.ext rfl (Prod.ext (p.labels (by omega) hr hs) (Prod.ext ha hi))

include p in
private theorem Preview.peer_on (hk : k + 3 ≤ n) (hr : R k v z) {d : Schedule.Address (h - a)} {i : Fin Y}
    (e : U.Contact) (t : Bool) (j : U.Place e) (he : U.reserved e t j = ((v, d), i)) :
    let x := Packing.peer U.plugs ((v, d), i)
    let y := Packing.peer V.plugs ((z, d), i)
    R (k + 1) x.1.1 y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2 := by
  have hv : unitEnds e.1 t = v := congrArg (·.1.1) he
  obtain ⟨c, hz, hp, hm, hc⟩ := p.opposite (by omega) hr e.1 t hv
  obtain ⟨f, rfl, ha⟩ := Chart.link_exists e c hm
  let l : V.Place f := ⟨j.val, hc ▸ j.isLt⟩
  have hs (b) : (U.anchor e b).2 = (V.anchor f b).2 :=
    Chart.Matches.site _ _ hm ha b
  have hr' : R k (unitEnds e.1 t) (unitEnds f.1 t) := by rw [hv, hz]; exact hr
  have hf : V.reserved f t l = ((z, d), i) := by
    have eq := p.slot_eq (by omega) t hr' (p.widen (by omega) hp) (hs t) ha (i := j) (j := l) rfl
    exact Prod.ext (Prod.ext hz ((hs t).symm.trans (congrArg (·.1.2) he)))
      (eq.symm.trans (congrArg Prod.snd he))
  rw [← he, ← hf, U.peer_at, V.peer_at]
  refine ⟨hp, hs (!t), p.slot_eq (by omega) (!t) hp ?_ (hs (!t)) ha rfl⟩
  rw [Bool.not_not]
  exact p.widen (by omega) hr'

include p in
/-- The extra radius compares both the near and far reservations. -/
theorem Preview.peer (hk : k + 3 ≤ n) (hr : R k v z) (d : Schedule.Address (h - a)) (i : Fin Y) :
    let x := Packing.peer U.plugs ((v, d), i)
    let y := Packing.peer V.plugs ((z, d), i)
    R (k + 1) x.1.1 y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2 := by
  by_cases hu : ∃ e t j, U.reserved e t j = ((v, d), i)
  · obtain ⟨e, t, j, he⟩ := hu
    exact p.peer_on hk hr e t j he
  by_cases hv : ∃ f t j, V.reserved f t j = ((z, d), i)
  · obtain ⟨f, t, j, hf⟩ := hv
    obtain ⟨he, hd, hi⟩ := p.symm.peer_on hk hr f t j hf
    exact ⟨he, hd.symm, hi.symm⟩
  rw [U.peer_unused _ hu, V.peer_unused _ hv]
  exact ⟨p.widen (by omega) hr, rfl, rfl⟩

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # The forms of links in a reset graph -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ}
  {B' c : ℝ} [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

local notation "L" => terminalWidth Δ Y
local notation "SiteAddr" => Schedule.Address (h - a)
local notation "Part" => Child.Part R Δ (h - a)

inductive PartLink (mode : Bool) : U.G.V → Part → U.G.V → Part → Prop where
  | rotor (v s r t) (he : t ∈ R.support r) : PartLink mode v (.inl (s, r)) v (.inl (s, t))
  | peer (v s i z t j) (he : Packing.peer U.plugs ((v, s), i) = ((z, t), j)) :
      PartLink mode v (.inl (s, R.root true i)) z (.inl (t, R.root true j))
  | enter (v s i) : PartLink mode v (.inl (s, R.root false i)) v (.inr ((s, i), Tree.root L))
  | leave (v s i) : PartLink mode v (.inr ((s, i), Tree.root L)) v (.inl (s, R.root false i))
  | tree (v s i p q) (he : q ∈ Tree.adj p) : PartLink mode v (.inr ((s, i), p)) v (.inr ((s, i), q))
  | bridge (v s i z t j) (he : ((z, t), j) ∈ U.switch.near ((v, s), i)) :
      PartLink mode v (.inr ((s, i), Tree.tip (U.pins _ ⟨_, he⟩)))
        z (.inr ((t, j), Tree.tip (U.pins _ ⟨_, U.switch.sym _ _ he⟩)))
  | tether (v s i z t j) (hm : mode = true) (he : ((z, t), j) ∈ terminalNear U.G.N D Y ((v, s), i)) :
      PartLink mode v (.inl (s, R.root false i)) z (.inl (t, R.root false j))

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Translating between hardware links and numbered parts -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

private theorem detour_cases {X : Type} [Fintype X] {l : ℕ} (sw : Detour.Switch X l)
    (x : X) (p : Tree.Node l) {q : Detour.Hub X l} (hq : q ∈ sw.adj (.inr (x, p))) :
    (∃ t ∈ Tree.adj p, q = .inr (x, t)) ∨ (p = Tree.root l ∧ q = .inl x) ∨
    (∃ y, ∃ h : y ∈ sw.near x, p = Tree.tip (sw.pin x ⟨y, h⟩) ∧
      q = .inr (y, Tree.tip (sw.pin y ⟨x, sw.sym _ _ h⟩))) := by
  rcases mem_union.mp hq with hq|hq
  · rcases mem_union.mp hq with hq|hq
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
      exact .inl ⟨t, ht, rfl⟩
    · split_ifs at hq with hp
      · exact .inr (.inl ⟨hp, mem_singleton.mp hq⟩)
      · exact (Finset.notMem_empty _ hq).elim
  · obtain ⟨⟨y, t⟩, ht, rfl⟩ := mem_image.mp hq
    obtain ⟨he, hp, ht⟩ := (mem_filter.mp ht).2
    exact .inr (.inr ⟨y, he, hp.symm, congrArg (fun i => Sum.inr (y, i)) ht.symm⟩)

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ}
  {B' c : ℝ} [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

local notation "L" => terminalWidth Δ Y
local notation "SiteAddr" => Schedule.Address (h - a)
local notation "Part" => Child.Part R Δ (h - a)

variable (fits : U.Fits R c) (mode : Bool)
local notation "parts" => (Setup.parts U R fits)
local notation "links" => (Rotor.links R (switch U) (Packing.peer (plugs U)))

private theorem core_link {x y : (U.graph R fits).V} (he : y ∈ links x) :
    PartLink U R mode (parts x).1 (parts x).2 (parts y).1 (parts y).2 := by
  rcases x with ⟨⟨v, s⟩, r⟩|⟨⟨⟨v, s⟩, i⟩, p⟩
  · rcases mem_union.mp he with he|he
    · obtain ⟨⟨⟨z, t⟩, q⟩, hq, rfl⟩ := mem_image.mp he
      rcases (R.mem_net ..).mp hq with ⟨hx, hq⟩|⟨i, hi, hq⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
        exact .rotor _ _ _ _ hq
      · change r = R.root true i at hi
        subst r
        generalize hh : Packing.peer U.plugs ((v, s), i) = j at hq
        obtain ⟨⟨z', t'⟩, j⟩ := j
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
        exact .peer _ _ _ _ _ _ hh
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      have hr : r = R.root false i := (mem_filter.mp hi).2
      subst r
      exact .enter _ _ _
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    rcases detour_cases U.switch _ _ hq with ⟨t, ht, rfl⟩|⟨rfl, rfl⟩|⟨⟨⟨z, t⟩, j⟩, hn, rfl, rfl⟩
    · exact .tree _ _ _ _ _ ht
    · exact .leave _ _ _
    · exact .bridge _ _ _ _ _ _ hn

theorem part_link {x y : (U.graph R fits).V} (he : y ∈ U.neighbors R fits mode x) :
    PartLink U R mode (parts x).1 (parts x).2 (parts y).1 (parts y).2 := by
  cases mode
  · exact core_link U R fits false he
  rcases mem_union.mp he with he|he
  · exact core_link U R fits true he
  · split_ifs at he with hx
    · obtain ⟨⟨⟨z, t⟩, j⟩, hz, rfl⟩ := mem_image.mp he
      have hv := hx.choose_spec
      generalize hx.choose = i at hv hz
      obtain ⟨⟨v, s⟩, i⟩ := i
      rw [← hv]
      exact .tether _ _ _ _ _ _ rfl hz
    · exact (Finset.notMem_empty _ he).elim

private theorem from_core (x y : (U.graph R fits).V) (hy : y ∈ links x) :
    y ∈ U.neighbors R fits mode x := by
  cases mode
  · exact hy
  · exact (U.graph R fits).sub _ hy

set_option maxHeartbeats 650000 in
theorem link_part {x y : U.G.V} {s t : Part} (he : PartLink U R mode x s y t) :
    (parts).symm (y, t) ∈ U.neighbors R fits mode ((parts).symm (x, s)) := by
  cases he with
  | rotor j p q he =>
    apply from_core U R fits mode
    exact R.links_net U.switch _ ((R.mem_net ..).mpr (.inl ⟨rfl, he⟩))
  | peer i p z j q he =>
    apply from_core U R fits mode
    apply R.links_net
    apply (R.mem_net ..).mpr
    exact .inr ⟨p, rfl, by rw [he]⟩
  | enter j i =>
    apply from_core U R fits mode
    exact R.links_detour U.switch (Packing.peer U.plugs) (v:=.inl ((x, j), i)) (mem_singleton_self _)
  | leave j i =>
    apply from_core U R fits mode
    exact R.links_detour U.switch (Packing.peer U.plugs) (U.switch.adj_symm (.inl ((x, j), i)) _ (mem_singleton_self _))
  | tree j i p q he =>
    apply from_core U R fits mode
    exact R.links_detour U.switch (Packing.peer U.plugs) (U.switch.adj_inner ((x, j), i) he)
  | bridge j i z q l he =>
    apply from_core U R fits mode
    have ht := U.switch.adj_bridge _ _ he
    have heq : U.switch.pin = U.pins := rfl
    rw [heq] at ht
    have link := R.links_detour U.switch (Packing.peer U.plugs) ht
    exact link
  | tether i p z j q hm he =>
    subst mode
    have hh := R.input_full U.switch (Packing.peer U.plugs) (terminalNear U.G.N D Y) he
    exact hh

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Transporting a child link between matching parent neighborhoods -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ}
    {B' : ℝ} {U V : Setup S h u a Δ D Y w B'} {full : Bool}
    {P : U.Reading full} {Q : V.Reading full} {T : Relation U V} {k n : ℕ}

namespace Preview
variable (p : Preview P Q T n) {x x' : U.G.V} {y y' : V.G.V}
    {s t : Schedule.Address (h - a)} {i j : Fin Y}
include p

private theorem move_terminal {C : U.G.V → Finset U.G.V} {C' : V.G.V → Finset V.G.V}
    {L : ℕ} (hr : T k x y) (hc : ∀ v ∈ C x, ∃ z ∈ C' y, T (k + 1) v z)
    (he : ((x', t), j) ∈ terminalNear C L Y ((x, s), i)) :
    ∃ z, ((z, t), j) ∈ terminalNear C' L Y ((y, s), i) ∧ T (k + 1) x' z := by
  rcases (mem_near ..).mp (mem_product.mp he).1 with eq | ⟨hv, ht⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨y, mem_product.mpr ⟨near_self _ _ _, mem_univ _⟩, p.widen (by omega) hr⟩
  obtain ⟨z, hz, r⟩ := hc _ hv
  exact ⟨z, mem_product.mpr ⟨(mem_near ..).mpr (.inr ⟨hz, ht⟩), mem_univ _⟩, r⟩

private theorem pin_eq (hn : k < n) (hr : T k x y) (ht : T n x' y')
    (he : ((x', t), j) ∈ terminalNear U.G.C Δ Y ((x, s), i))
    (hf : ((y', t), j) ∈ terminalNear V.G.C Δ Y ((y, s), i)) :
    U.pins _ ⟨_, he⟩ = V.pins _ ⟨_, hf⟩ :=
  U.chart.treePin_eq V.chart (p.maps hn hr) (p.symm.maps hn hr)
    U.hΔ U.deg V.deg s i _ _ (Prod.ext (p.labels hn hr ht) rfl)

/-- Both parts of a link are unchanged when its parent hosts are relabeled. -/
theorem move_link (R : Rotor F Y w) (mode : Bool) (hm : mode = true → full = true)
    {i j : Child.Part R Δ (h - a)} (hn : k + 4 ≤ n) (hr : T k x y)
    (hx : PartLink U R mode x i x' j) :
    ∃ y', PartLink V R mode y i y' j ∧ T (k + 1) x' y' := by
  have hk : k < n := by omega
  have hw : T (k + 1) x y := p.widen (by omega) hr
  cases hx with
  | rotor s r t he => exact ⟨y, .rotor _ _ _ _ he, hw⟩
  | enter s i => exact ⟨y, .enter _ _ _, hw⟩
  | leave s i => exact ⟨y, .leave _ _ _, hw⟩
  | tree s i b c he => exact ⟨y, .tree _ _ _ _ _ he, hw⟩
  | peer s i z t j he =>
    have hp := p.peer (by omega) hr s i
    rw [he] at hp
    exact ⟨_, .peer _ _ _ _ _ _ (Prod.ext (Prod.ext rfl hp.2.1.symm) hp.2.2.symm), hp.1⟩
  | bridge s i z t j he =>
    obtain ⟨b, hb, hz⟩ := p.move_terminal hr (fun _ h => p.neighbor hk hr h) he
    have hf := p.pin_eq hk hr (p.widen hk hz) he hb
    have hg := p.pin_eq (by omega) hz (p.widen hk.le hr)
      (U.switch.sym _ _ he) (V.switch.sym _ _ hb)
    rw [hf, hg]
    exact ⟨b, .bridge _ _ _ _ _ _ hb, hz⟩
  | tether s i z t j ha he =>
    have hh := hm ha
    subst full
    have hc (v) (hv : v ∈ U.G.N x) : ∃ b ∈ V.G.N y, T (k + 1) v b := by
      obtain ⟨q, hq, _⟩ := (P.links _ _).mp hv
      have hb := hq ▸ p.next hr q
      exact ⟨_, (p.links hk hr (p.widen hk hb)).mp hv, hb⟩
    obtain ⟨b, hb, hz⟩ := p.move_terminal hr hc he
    exact ⟨b, .tether _ _ _ _ _ _ ha hb, hz⟩

end Preview
end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Reconstructing child adjacency from the parent computation -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ}
  {B' c : ℝ} [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

local notation "Part" => Child.Part R Δ (h - a)

omit [NeZero Y] [NeZero w] in
private theorem part_parent (full : Bool) {v z : U.G.V} {i j : Part}
    (e : PartLink U R full v i z j) : z ∈ insert v (U.adj full v) := by
  have sub (v : U.G.V) : insert v (U.G.C v) ⊆ insert v (U.adj full v) := by
    cases full
    · exact subset_rfl
    · exact insert_subset_insert _ (U.G.sub v)
  cases e with
  | rotor | enter | leave | tree => exact mem_insert_self ..
  | peer s i z t j he =>
    have ht := U.peer_host v s i
    rw [he] at ht
    exact sub _ ht
  | bridge s i z t j he =>
    exact sub _ (Chart.near_host (mem_product.mp he).1)
  | tether s i z t j hm he =>
    subst full
    exact Chart.near_host (mem_product.mp he).1

theorem parent_mem (fits : U.Fits R c) (full : Bool) {x y : (U.graph R fits).V}
    (he : y ∈ U.neighbors R fits full x) :
    (U.parts R fits y).1 ∈ insert (U.parts R fits x).1 (U.adj full (U.parts R fits x).1) :=
  part_parent U R full (part_link U R fits full he)

variable {U} {V : Setup S h u a Δ D Y w B'} {full : Bool} {k n : ℕ}
    {P : U.Reading full} {Q : V.Reading full} {T : Relation U V}

theorem Preview.adjacent (p : Preview P Q T n) (R : Rotor F Y w) (fu : U.Fits R c) (fv : V.Fits R c)
    (mode : Bool) (hm : mode = true → full = true) {x x' : (U.graph R fu).V} {y : (V.graph R fv).V}
    (hn : k + 4 ≤ n) (hr : T k (U.parts R fu x).1 (V.parts R fv y).1)
    (he : (U.parts R fu x).2 = (V.parts R fv y).2) (hx : x' ∈ U.neighbors R fu mode x) :
    ∃ y' ∈ V.neighbors R fv mode y, T (k + 1) (U.parts R fu x').1 (V.parts R fv y').1 ∧
      (U.parts R fu x').2 = (V.parts R fv y').2 := by
  obtain ⟨z, ha, hz⟩ := p.move_link R mode hm hn hr (part_link U R fu mode hx)
  rw [he] at ha
  have hh := link_part V R fv mode ha
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at hh
  refine ⟨_, hh, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact ⟨hz, rfl⟩

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-!
# Numbering child neighbors by relative names

Slot zero is reserved for the child itself. Number its strict
neighbors by the return hop at the parent and the hardware suffix.
The resulting order needs no ambient host names.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Coloring Packing Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fits : U.Fits R c)

private def coord (x y : (U.graph R fits).V) :=
  (U.chart.label (U.parts R fits x).1 (U.parts R fits y).1, (U.parts R fits y).2)

private def candidates (mode : Bool) (x : (U.graph R fits).V) :=
  ((U.neighbors R fits mode x).image (U.coord R fits x)).erase (U.coord R fits x x)

private theorem card_candidates (mode : Bool) (x : (U.graph R fits).V) :
    (U.candidates R fits mode x).card < 2 ^ (Child.width D Y mode) := by
  refine lt_of_le_of_lt (card_erase_le.trans card_image_le) ?_
  cases mode
  · exact Nat.lt_succ_of_le ((U.result R fits).core_degree x)
  · have hd := (U.result R fits).full_degree x
    have ht := Nat.le_pow_clog (by decide : 1 < 2) (4 + terminalWidth D Y)
    change ((U.result R fits).full x).card < 2 ^ Nat.clog 2 (4 + terminalWidth D Y)
    omega

private def number {A : Type} (s : Finset A) (x : A) : ℕ :=
  if hp : x ∈ s then (s.equivFin ⟨x, hp⟩).val + 1 else 0

private theorem number_le {A : Type} (s : Finset A) (x : A) : number s x ≤ s.card := by
  unfold number
  split
  · exact (s.equivFin _).isLt
  · exact Nat.zero_le _

private theorem number_inj {A : Type} (s : Finset A) (x : A) :
    Set.InjOn (number s) (insert x (s : Set A)) := by
  intro i hi j hj he
  unfold number at he
  split at he <;> split at he
  · exact congrArg Subtype.val (s.equivFin.injective (Fin.ext (Nat.add_right_cancel he)))
  · omega
  · omega
  · rename_i h₁ h₂
    exact (hi.resolve_right h₁).trans (hj.resolve_right h₂).symm

def index (full : Bool) (x y : (U.graph R fits).V) : B (Child.width D Y full) :=
  ⟨number (U.candidates R fits full x) (U.coord R fits x y),
    (number_le ..).trans_lt (U.card_candidates R fits full x)⟩

theorem index_self (full : Bool) (x : (U.graph R fits).V) : U.index R fits full x x = 0 := by
  apply Fin.ext
  simp [index, number, candidates]

theorem index_inj (full : Bool) (P : U.Reading full) (x : (U.graph R fits).V) :
    Set.InjOn (U.index R fits full x) (↑(insert x (U.neighbors R fits full x))) := by
  let f := U.coord R fits x
  let A := U.candidates R fits full x
  let base := (U.parts R fits x).1
  have info (i : (U.graph R fits).V) (hi : i ∈ insert x (U.neighbors R fits full x)) :
      f i ∈ insert (f x) (A : Set _) ∧
        (f i).1.elim base (U.post.nav base) = (U.parts R fits i).1 := by
    have hm : (U.parts R fits i).1 ∈ insert base (U.adj full base) := by
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_insert_self ..
      · exact U.parent_mem R fits full hi
    refine ⟨?_, ?_⟩
    · by_cases he : f i = f x
      · exact .inl he
      · have hi' := (mem_insert.mp hi).resolve_left (mt (congrArg f) he)
        exact .inr (mem_erase.mpr ⟨he, mem_image_of_mem _ hi'⟩)
    · change (U.chart.label base _).elim base _ = _
      rw [P.chart]
      refine label_spec _ ((mem_insert.mp hm).imp_right (fun h => ?_))
      obtain ⟨j, hj, _⟩ := (P.links _ _).mp h
      exact ⟨j, hj⟩
  intro i hi j hj he
  obtain ⟨hi, di⟩ := info i hi
  obtain ⟨hj, dj⟩ := info j hj
  have hh : f i = f j := number_inj A (f x) hi hj (congrArg Fin.val he)
  apply (U.parts R fits).injective
  exact Prod.ext (di.symm.trans (hh ▸ dj)) (congrArg (fun t => t.2) hh)

namespace Preview

variable {U} {V : Setup S h u a Δ D Y w B'} {full : Bool} {n k : ℕ}
    {P : U.Reading full} {Q : V.Reading full} {T : Relation U V} (p : Preview P Q T n)
    (R : Rotor F Y w) (fu : U.Fits R c) (fv : V.Fits R c)
    {x x' : (U.graph R fu).V} {y y' : (V.graph R fv).V}
    (hk : k + 4 ≤ n) (hr : T k (U.parts R fu x).1 (V.parts R fv y).1)
    (he : (U.parts R fu x).2 = (V.parts R fv y).2)
    (hr' : T n (U.parts R fu x').1 (V.parts R fv y').1)
    (he' : (U.parts R fu x').2 = (V.parts R fv y').2)

include p hk hr he hr' he'

private theorem neighbor_forward (mode : Bool) (hm : mode = true → full = true)
    (hx : x' ∈ U.neighbors R fu mode x) : y' ∈ V.neighbors R fv mode y := by
  obtain ⟨z, hz, ht, heq⟩ := p.adjacent R fu fv mode hm hk hr he hx
  have same : z = y' := (V.parts R fv).injective (Prod.ext
    ((p.same (p.widen (by omega) ht) hr').mp rfl) (heq.symm.trans he'))
  rwa [same] at hz

theorem neighbors_iff (mode : Bool) (hm : mode = true → full = true) :
    x' ∈ U.neighbors R fu mode x ↔ y' ∈ V.neighbors R fv mode y :=
  ⟨p.neighbor_forward R fu fv hk hr he hr' he' mode hm,
   p.symm.neighbor_forward R fv fu hk hr he.symm hr' he'.symm mode hm⟩

omit he in
private theorem same_coord : U.coord R fu x x' = V.coord R fv y y' :=
  Prod.ext (p.labels (by omega) hr hr') he'

omit hr' he' in
private theorem image_sub :
    (U.neighbors R fu full x).image (U.coord R fu x) ⊆
      (V.neighbors R fv full y).image (V.coord R fv y) := by
  intro a ha
  obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
  obtain ⟨b, hb, ht, heq⟩ := p.adjacent R fu fv full id hk hr he hz
  exact mem_image.mpr ⟨b, hb, (p.same_coord R fu fv hk hr (p.widen (by omega) ht) heq).symm⟩

theorem idx_match : U.index R fu full x x' = V.index R fv full y y' := by
  have hset := subset_antisymm (p.image_sub R fu fv hk hr he)
    (p.symm.image_sub R fv fu hk hr he.symm)
  have self := p.same_coord R fu fv hk hr (p.widen (by omega) hr) he
  have eq := p.same_coord R fu fv hk hr hr' he'
  apply Fin.ext
  change number (U.candidates R fu full x) _ = number (V.candidates R fv full y) _
  unfold candidates
  rw [self, hset, eq]

end Preview
end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Reassembling a reset from graph headers and block decisions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
open Coloring
variable {F : Type} (A D : Template F)

abbrev graph := Format.pair (Neighborhood.Rows D.scheme.m D.scheme.d)
  (.vec D.scheme.m (.pair (.pair .bit .bit) (Group.Flags D.scheme.d)))

def header (r : D.format.obj) : (graph D).obj :=
  (D.nav r, fun v => ((D.live r v, D.frozen r v), D.flags r v))

abbrev body := Format.vec D.scheme.m (.vec D.scheme.h (output A D))

def assemble (r : (Format.pair (graph D) (body A D)).obj) : (whole A D).obj :=
  ((fun v => (r.1.1 v, fun j => (r.2 v j).1.1),
    fun v => ((r.1.2 v).1, (r.1.2 v).2, fun j => (r.2 v j).1.2)),
    fun v j => (r.2 v j).2)

theorem assemble_part (x : (whole A D).obj) :
    assemble A D (header D x.1, part A D x) = x := rfl

def assembleCost := (Format.pair (graph D) (body A D)).width + 2 * (whole A D).width

theorem assemble_net [Field F] :
    Circuit F (.pair (graph D) (body A D)) (whole A D) (assemble A D) (assembleCost A D) := by
  let idx : (whole A D).pins → (Format.pair (graph D) (body A D)).pins
    | .inl (.inl (v, .inl j)) => .inl (.inl (v, j))
    | .inl (.inl (v, .inr (b, j))) => .inr (v, b, .inl (.inl j))
    | .inl (.inr (v, .inl j)) => .inl (.inr (v, .inl j))
    | .inl (.inr (v, .inr (.inl j))) => .inl (.inr (v, .inr j))
    | .inl (.inr (v, .inr (.inr (b, j)))) => .inr (v, b, .inl (.inr j))
    | .inr (v, b, j) => .inr (v, b, .inr j)
  apply Circuit.project idx
  rintro _ ((⟨v, j|⟨b, j⟩⟩|⟨v, j|j|⟨b, j⟩⟩)|⟨v, b, j⟩) <;> rfl

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
end

/-! # Applying a selected mixer to the short fields of every host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
open Coloring
variable {F : Type} (A : Template F) (a k : ℕ) (ha : a ≤ A.scheme.h)
local notation "G" => Mixing.Groups A.scheme.h a (data A) A.scheme.m
local notation "D" => Format.pair (Format.addr A.scheme.h) (Mixing.Data A.scheme.h (data A) A.scheme.m)
local notation "R" => pair A k
local notation "B" => bank A a k

private def split (x : (R).obj) : (D).obj :=
  (x.2.1, fun v i => ((x.1.1 v).2 i, A.counter x.1 v i))

private def join (x : (Format.pair R G).obj) : (B).obj :=
  fun v => (A.nav x.1.1 v, fun i => (x.1.2.2 v, A.flags x.1.1 v, x.2 v i))

def packetCost := 10 * (R).width + 2 * (D).width + (G).width + 2 * (B).width + Mixing.applyCost A.scheme.h (data A) A.scheme.m

variable [Field F]

private theorem split_net : Circuit F R D (split A k) ((R).width + 2 * (D).width) := by
  let idx : (D).pins → (R).pins
    | .inl j => .inr (.inl j)
    | .inr (v, i, .inl j) => .inl (.inl (v, .inr (i, j)))
    | .inr (v, i, .inr j) => .inl (.inr (v, .inr (.inr (i, j))))
  exact Circuit.project idx (by rintro _ (j|⟨v, i, j|j⟩) <;> rfl)

private theorem join_net : Circuit F (.pair R G) B (join A a k) ((Format.pair R G).width + 2 * (B).width) := by
  let idx : (B).pins → (Format.pair R G).pins
    | (v, .inl j) => .inl (.inl (.inl (v, .inl j)))
    | (v, .inr (_, .inl j)) => .inl (.inr (.inr (v, j)))
    | (v, .inr (_, .inr (.inl j))) => .inl (.inl (.inr (v, .inr (.inl j))))
    | (v, .inr (i, .inr (.inr j))) => .inr (v, i, j)
  exact Circuit.project idx (by rintro _ ⟨v, j|⟨i, j|j|j⟩⟩ <;> rfl)

theorem packet_net : Circuit F R B (packet A a k ha) (packetCost A a k) := by
  have mix := (split_net A k).comp (Mixing.apply_mixer A.scheme.h a ha (data A) A.scheme.m)
  have net := ((Circuit.id F R).pair mix).comp (join_net A a k)
  exact net.mono (by rw [packetCost, Format.width_pair R G]; omega)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
end

/-! # Old vertices and exterior spans resident at a reset station -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  (U V : Setup S h u a Δ D Y w B') {R : Rotor F Y w}
  {σ : Cell a} {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}

def Tags (σ : Cell a) (v : U.G.V) (z : V.G.V) :=
  ∀ j, U.Z.group j = σ → U.tag v j = V.tag z j

private theorem positive_arity (t : U.G.diagram.V) :
    0 < U.G.diagram.arity t ↔ ∃ j, 0 < S.width U.r (U.post.vertex t, j) := by
  have he : 0 < U.G.diagram.arity t ↔ Nonempty (S.LocalPin U.r (U.post.vertex t)) := by
    rw [← Fintype.card_pos_iff, ← Fintype.card_congr (U.post.pin t)]
    simp only [Diagram.Port, Fintype.card_sum, card_slots, Diagram.arity]
  rw [he]
  exact ⟨fun ⟨⟨j, i⟩⟩ => ⟨j, i.pos⟩, fun ⟨j, hj⟩ => ⟨⟨j, ⟨0, hj⟩⟩⟩⟩

private theorem exists_vertex (v : U.G.V) (j : Cell h) (t : B S.e) (ht : 0 < (U.pat v j).width 0 t) :
    ∃ x, 0 < U.G.diagram.arity x ∧ U.G.units.place x = (v, j) := by
  let b : S.Vtx := (U.post.host v, U.post.block j, 0)
  obtain ⟨x, hx⟩ := U.post.cover ⟨(b, t), ⟨0, ht⟩⟩
  change U.post.vertex x = b at hx
  refine ⟨x, (U.positive_arity x).mpr ⟨t, by rw [hx]; exact ht⟩, ?_⟩
  rw [U.post.vertex_eq] at hx
  exact Prod.ext (U.post.host.injective (Prod.mk.inj hx).1)
    (U.post.block.injective (Prod.mk.inj (Prod.mk.inj hx).2).1)

variable {U V} [NeZero Y] [NeZero w] {fit : U.Fits R c} {fit' : V.Fits R c}
  (p : Agree U V σ v z) (ht : U.Tags V σ v z)

include p ht in
omit [NeZero Y] [NeZero w] in
theorem Tags.symm : V.Tags U σ z v := fun j hj => (ht j ((p.group j).trans hj)).symm

theorem owner_here {s : U.G.V × Cell h} (he : (U.result R fit).owner s = U.station R fit σ v loc) :
    U.Z.group s.2 = σ ∧ s.1 = v := by
  have := (U.place R fit).eq_symm_apply.mp he
  simp only [owner_place, Prod.mk.injEq] at this
  exact ⟨this.1, this.2.1⟩

include p in
theorem Agree.owner_here {s : U.G.V × Cell h}
    (he : (U.result R fit).owner s = U.station R fit σ v loc) :
    (V.result R fit').owner (z, s.2) = V.station R fit' σ z loc := by
  obtain ⟨v', j⟩ := s
  obtain ⟨hg, hv⟩ := Setup.owner_here he
  change v' = v at hv
  subst v'
  have hdrop := congrArg (fun b => (Site.drop a ((), b)).2) (p.leaf j hg)
  change ((U.Z.leaf (v, j)).drop a).2 = ((V.Z.leaf (z, j)).drop a).2 at hdrop
  simp only [station, Equiv.eq_symm_apply, owner_place, Prod.mk.injEq, true_and] at he ⊢
  rwa [← p.group, ← hdrop, ← p.terminal j hg]

abbrev Actors (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
    (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) :=
  Live (U.result R fit) (U.station R fit σ v loc)

def blockOf (t : U.Actors R fit σ v loc) : Cell h := (U.G.units.place t.val).2

theorem actor_label (t : U.Actors R fit σ v loc) :
    oldLabel U.post t.val = (U.tag v (blockOf t), 0) := by
  unfold oldLabel
  rw [U.post.vertex_eq, (Setup.owner_here t.2.2).2]
  rfl

private theorem block_inj : Function.Injective (blockOf (U := U) (fit := fit) (σ := σ) (v := v) (loc := loc)) := by
  intro i j he
  apply Subtype.ext
  apply U.post.vertex.injective
  rw [U.post.vertex_eq, U.post.vertex_eq, (owner_here i.2.2).2, (owner_here j.2.2).2]
  unfold blockOf at he
  rw [he]

include p ht in
private theorem Agree.actor_map (t : U.Actors R fit σ v loc) :
    ∃ t' : V.Actors R fit' σ z loc, blockOf t = blockOf t' := by
  obtain ⟨j, hj⟩ := (U.positive_arity t.val).mp t.2.1
  have htag := ht (blockOf t) (Setup.owner_here t.2.2).1
  rw [U.post.vertex_eq, (Setup.owner_here t.2.2).2] at hj
  change 0 < (S.decode (U.tag v (blockOf t))).width 0 j at hj
  rw [htag] at hj
  obtain ⟨x, hx, he⟩ := V.exists_vertex _ _ j hj
  refine ⟨⟨x, hx, by rw [he]; exact p.owner_here t.2.2⟩, (congrArg Prod.snd he).symm⟩

include p ht in
theorem Agree.actors :
    ∃ e : U.Actors R fit σ v loc ≃ V.Actors R fit' σ z loc, ∀ t, blockOf (e t) = blockOf t :=
  Dispatch.equivalent _ _ block_inj block_inj (p.actor_map ht) (p.symm.actor_map (ht.symm p))

include p ht in
theorem Agree.border_map (t : U.post.toPresentation.BorderSpan)
    (he : (U.result R fit).owner (U.G.units.place t.val.1) = U.station R fit σ v loc) :
    ∃ j : V.post.toPresentation.BorderSpan,
      (V.result R fit').owner (V.G.units.place j.val.1) = V.station R fit' σ z loc ∧
      (V.G.units.place j.val.1).2 = (U.G.units.place t.val.1).2 ∧ j.val.2 = t.val.2 ∧
      V.post.toPresentation.borderWidth j = U.post.toPresentation.borderWidth t := by
  let i := (U.G.units.place t.val.1).2
  have hl : U.pat v i = V.pat z i := congrArg S.decode (ht i (Setup.owner_here he).1)
  have hv : U.post.vertex t.val.1 = (U.post.host v, U.post.block i, 0) := by
    rw [U.post.vertex_eq, (Setup.owner_here he).2]
  have h := t.property
  rw [hv] at h
  have hm : 0 < (V.pat z i).width 0 t.val.2 := by rw [← hl]; exact h.1
  obtain ⟨x, _, hx⟩ := V.exists_vertex _ _ _ hm
  have hz : V.post.vertex x = (V.post.host z, V.post.block i, 0) := by rw [V.post.vertex_eq, hx]
  have hh : S.peer V.r (V.post.vertex x, t.val.2) = none := by
    rw [hz]
    have hs : (U.pat v i).peer 0 t.val.2 = none := by simpa [pat, tag, Scheme.peer, Scheme.pattern] using h.2
    rw [hl] at hs
    simpa [pat, tag, Scheme.peer, Scheme.pattern] using hs
  let j : V.post.toPresentation.BorderSpan := ⟨(x, t.val.2), by rw [hz]; exact hm, hh⟩
  refine ⟨j, ?_, congrArg Prod.snd hx, rfl, ?_⟩
  · change (V.result R fit').owner (V.G.units.place x) = _
    rw [hx]; exact p.owner_here he
  · change S.width V.r (V.post.vertex x, _) = S.width U.r (U.post.vertex t.val.1, _)
    rw [hz, hv]
    exact congrArg (fun p : Pattern F S.d S.k S.e => p.width 0 t.val.2) hl.symm

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # The visible and hidden carriers at matching reset stations -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ)

abbrev Seen := Visible U.post (U.result R fit) (U.station R fit σ v loc)
abbrev Unseen := Hidden (U.result R fit) (U.station R fit σ v loc)

def visibleKey (t : U.Seen R fit σ v loc) := U.portKey R fit _ (.inl t)
def hiddenKey (t : U.Unseen R fit σ v loc) := U.portKey R fit _ (.inr t)

theorem visible_inj : Function.Injective (U.visibleKey R fit σ v loc) :=
  fun _ _ he => Sum.inl.inj (U.portKey_injective R fit _ he)

theorem hidden_inj : Function.Injective (U.hiddenKey R fit σ v loc) :=
  fun _ _ he => Sum.inr.inj (U.portKey_injective R fit _ he)

variable {U R fit σ v loc} {V : Setup S h u a Δ D Y w B'} {fit' : V.Fits R c}
  {z : V.G.V} {Q : Relation U V} {k n : ℕ}

theorem distinct_keys (j : U.Seen R fit σ v loc) (t : V.Unseen R fit' σ z loc) :
    U.visibleKey R fit σ v loc j ≠ V.hiddenKey R fit' σ z loc t := by
  rcases j with ⟨j | ⟨q, b⟩, hj⟩ <;> rcases t with ⟨e|e|e, he⟩ <;>
    simp [visibleKey, hiddenKey, portKey]

variable (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
  (ht : U.Tags V σ v z)

include p hk hr ht in
theorem Region.visible_map (t : U.Seen R fit σ v loc) :
    ∃ j : V.Seen R fit' σ z loc, U.visibleKey R fit σ v loc t = V.visibleKey R fit' σ z loc j ∧
      visibleWidth U.post (U.result R fit) t.val = visibleWidth V.post (V.result R fit') j.val := by
  rcases t with ⟨q | ⟨e, b⟩, he⟩
  · obtain ⟨j, hj, hb, hs, hw⟩ := (p.toSurvey.agree (by omega) hr).border_map (fit' := fit') ht q he
    refine ⟨⟨.inl j, hj⟩, ?_, hw.symm⟩
    exact congrArg₂ PortId.border hb.symm (congrArg Fin.val hs.symm)
  · obtain ⟨f, hf, r⟩ := p.raw_here (fit' := fit') hk hr (raw_at.mp he)
    let g : (V.result R fit').Survivors := ⟨f, mt (r.loop p (by omega)).mpr e.property⟩
    exact ⟨⟨.inr (g, b), raw_at.mpr hf⟩, congrArg (PortId.line true b) (r.key b), rfl⟩

include p hk hr ht in
theorem Region.visible :
    ∃ e : U.Seen R fit σ v loc ≃ V.Seen R fit' σ z loc, ∀ t,
      V.visibleKey R fit' σ z loc (e t) = U.visibleKey R fit σ v loc t ∧
      visibleWidth V.post (V.result R fit') (e t).val = visibleWidth U.post (U.result R fit) t.val := by
  have a := p.visible_map (fit := fit) (fit' := fit') (loc := loc) hk hr ht
  have b := p.symm.visible_map (fit := fit') (fit' := fit) (loc := loc) hk hr
    (ht.symm (p.toSurvey.agree (by omega) hr))
  obtain ⟨e, he⟩ := Dispatch.equivalent _ _ (U.visible_inj R fit σ v loc) (V.visible_inj R fit' σ z loc)
    (fun x => (a x).imp (fun _ h => h.1)) (fun x => (b x).imp (fun _ h => h.1))
  refine ⟨e, fun t => ⟨he t, ?_⟩⟩
  obtain ⟨q, hq, hw⟩ := b (e t)
  rw [U.visible_inj R fit σ v loc (hq.symm.trans (he t))] at hw
  exact hw

include p hk hr in
private theorem Region.hidden_map (t : U.Unseen R fit σ v loc) :
    ∃ j : V.Unseen R fit' σ z loc, U.hiddenKey R fit σ v loc t = V.hiddenKey R fit' σ z loc j := by
  rcases t with ⟨e|e|e, he⟩
  · have h : demandSite (U.result R fit) e false = U.station R fit σ v loc := congrArg Prod.fst he
    obtain ⟨f, hf, r⟩ := p.old_here (fit' := fit') hk hr (old_at.mp h)
    exact ⟨⟨.inl f, Prod.ext (old_at.mpr hf) (old_at.mpr hf)⟩, congrArg (PortId.demand false) (r.name false)⟩
  · have h : demandSite (U.result R fit) e true = U.station R fit σ v loc := congrArg Prod.fst he
    obtain ⟨f, hf, r⟩ := p.old_here (fit' := fit') hk hr (old_at.mp h)
    exact ⟨⟨.inr (.inl f), Prod.ext (old_at.mpr hf) (old_at.mpr hf)⟩,
      congrArg (PortId.demand true) (r.name true)⟩
  · have h : supplySite (U.result R fit) e false = U.station R fit σ v loc := congrArg Prod.fst he
    obtain ⟨f, hf, r⟩ := p.raw_here (fit' := fit') hk hr (raw_at.mp h)
    have hh := (r.loop p (by omega)).mp ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)
    exact ⟨⟨.inr (.inr f), Prod.ext (raw_at.mpr hf) (hh.symm.trans (raw_at.mpr hf))⟩,
      congrArg (PortId.line false false) (r.key false)⟩

include p hk hr in
theorem Region.hidden :
    ∃ e : U.Unseen R fit σ v loc ≃ V.Unseen R fit' σ z loc, ∀ t,
      V.hiddenKey R fit' σ z loc (e t) = U.hiddenKey R fit σ v loc t :=
  Dispatch.equivalent _ _ (U.hidden_inj ..) (V.hidden_inj ..)
    (p.hidden_map hk hr) (p.symm.hidden_map hk hr)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Reading the same reset rule on matching port tapes -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ)

abbrev Pins := Port U.post (U.result R fit) (U.station R fit σ v loc)
abbrev Readings := Tape U.post (U.result R fit) (U.station R fit σ v loc)

def values (x : U.Readings R fit σ v loc) (j : Fin u) : U.Value R :=
  Sum.elim (fun i => inBits U.post _ _ x i.2 j i.1) (outBits U.post _ _ x j)

private theorem loop_port (e : U.Raw R) (h₁ : supplySite (U.result R fit) e false = U.station R fit σ v loc)
    (h₂ : supplySite (U.result R fit) e true = U.station R fit σ v loc) :
    supply U.post (U.result R fit) (U.station R fit σ v loc) e false h₁ = supply U.post (U.result R fit) (U.station R fit σ v loc) e true h₂ := by
  have he : ((U.result R fit).supply e).1 = ((U.result R fit).supply e).2 := h₁.trans h₂.symm
  simp only [supply, dite_eq_left he]

private theorem read_line (x : U.Readings R fit σ v loc) (j : Fin u) (e : U.Raw R) (t : Bool)
    (he : supplySite (U.result R fit) e t = U.station R fit σ v loc) :
    U.values R fit σ v loc x j (.inr e) = x (supply U.post (U.result R fit) (U.station R fit σ v loc) e t he)
      (j.cast (width_supply U.post (U.result R fit) (U.station R fit σ v loc) e t he).symm) := by
  change outBits U.post (U.result R fit) (U.station R fit σ v loc) x j e = _
  unfold outBits
  cases t
  · rw [dite_eq_left he]
  · by_cases hf : supplySite (U.result R fit) e false = U.station R fit σ v loc
    · rw [dite_eq_left hf]
      congr 1
      · exact U.loop_port R fit σ v loc e hf he
      · apply (Fin.heq_ext_iff ((width_supply ..).trans (width_supply ..).symm)).mpr
        rfl
    · rw [dite_eq_right hf, dite_eq_left he]

variable {U R fit σ v loc} {V : Setup S h u a Δ D Y w B'} {fit' : V.Fits R c}
  {z : V.G.V} {Q : Relation U V} {k n : ℕ}

def Reads (x : U.Readings R fit σ v loc) (y : V.Readings R fit' σ z loc) : Prop :=
  ∀ i j, U.portKey R fit _ i = V.portKey R fit' _ j →
    ∀ t t', t.val = t'.val → x i t = y j t'

variable (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
  {x : U.Readings R fit σ v loc} {y : V.Readings R fit' σ z loc} (hread : Reads x y)

include p hk hr hread in
theorem Region.alignment (j : Fin u) : Alignment R fit fit' σ v z loc
    (U.values R fit σ v loc x j) (V.values R fit' σ z loc y j) := by
  constructor
  · intro e f t he hf hn
    have he' := old_at.mpr he
    have hf' := old_at.mpr hf
    change inBits U.post _ _ x t j e = inBits V.post _ _ y t j f
    simp only [inBits, dite_eq_left he', dite_eq_left hf']
    refine hread _ _ ?_ _ _ rfl
    rw [demand_key, demand_key, hn]
  · intro e f t he hf hn
    have he' := raw_at.mpr he
    have hf' := raw_at.mpr hf
    have r := p.raw_pair hk hr he hf hn
    rw [U.read_line R fit σ v loc x j e t he', V.read_line R fit' σ z loc y j f t hf']
    refine hread _ _ ?_ _ _ rfl
    simp only [supply_key, r.loop p (by omega), r.key]

include p hk hr hread in
theorem Region.created : created U.post _ _ x = created V.post _ _ y := by
  apply Finset.prod_congr rfl
  intro j _
  exact (p.alignment hk hr hread j).value p hk hr

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Recovering old argument names from a posted local table -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ)

def oldKey (S : Scheme F) (b : Cell h) (k : B S.ℓ × B S.k) (j : B S.e) : PortId R h :=
  let pat := S.decode k.1
  if pat.peer k.2 j = none then .border b j.val
  else .demand (pat.direction k.2 j) (Encodable.encode (cellIndex h b, j, pat.direction k.2 j))

theorem origin_key (x : U.Actors R fit σ v loc) (j : B S.e)
    {p : Port U.post (U.result R fit) (U.station R fit σ v loc)}
    (hp : Origin U.post (U.result R fit) (U.station R fit σ v loc) x.val j p) :
    U.portKey R fit _ p = oldKey R S (blockOf x) (oldLabel U.post x.val) j := by
  unfold oldKey
  dsimp only
  let t := U.post.vertex x.val
  change _ = if (S.pattern U.r t).peer t.2.2 j = none then PortId.border _ _ else _
  cases hp with
  | outside q hq he =>
    have h : (S.pattern U.r t).peer t.2.2 j = none := by
      have h := q.property.2
      rw [hq] at h
      simpa [t, Scheme.peer] using h
    rw [ite_eq_left h, exterior_key, hq]
    rfl
  | inside e b he hs =>
    have ht : (U.post.span e b).1 = t := congrArg Prod.fst he
    have hj : U.post.stub e b = j := congrArg Prod.snd he
    have hb : U.G.ix e = blockOf x := by
      unfold blockOf
      apply U.post.block.injective
      rw [U.post.vertex_eq] at he
      exact congrArg (fun p : S.Span => p.1.2.1) he
    have hi : (S.pattern U.r t).peer t.2.2 j ≠ none := by
      rw [← ht, ← hj]
      exact (U.post.link e b).trans_ne (by simp)
    rw [ite_eq_right hi, demand_key]
    change PortId.demand b (endName U.post e b) =
      .demand (S.direction U.r (t, j)) (Encodable.encode (cellIndex h (blockOf x), j, S.direction U.r (t, j)))
    have hd : S.direction U.r (t, j) = b := (congrArg (S.direction U.r) he).symm.trans (U.post.dir e b)
    rw [hd, endName, hb, hj]

variable {U R fit σ v loc} {V : Setup S h u a Δ D Y w B'} {fit' : V.Fits R c}
  {z : V.G.V}

omit [Field F] in
private theorem original_congr {m n : B S.ℓ × B S.k} (h : m = n)
    (x : ∀ j : B S.e, Fin ((History.original S m).width j) → Bool)
    (y : ∀ j : B S.e, Fin ((History.original S n).width j) → Bool)
    (he : ∀ j t t', t.val = t'.val → x j t = y j t') :
    (History.original S m).weight x = (History.original S n).weight y := by
  subst n
  exact congrArg _ (funext fun j => funext fun t => he j t t rfl)

theorem Reads.previous {x : U.Readings R fit σ v loc} {y : V.Readings R fit' σ z loc}
    (r : Reads x y) (ht : U.Tags V σ v z)
    (i : U.Actors R fit σ v loc) (j : V.Actors R fit' σ z loc) (hb : blockOf i = blockOf j) :
    previous U.post _ _ x i = previous V.post _ _ y j := by
  have hl : oldLabel U.post i.val = oldLabel V.post j.val := by
    rw [actor_label, actor_label, ← hb, ht (blockOf i) (owner_here i.2.2).1]
  unfold Reset.previous
  apply original_congr hl
  intro t a b he
  apply r _ _ _ _ _ he
  have h₁ := U.origin_key R fit σ v loc i t (station_origin U.post _ _ i.val i.property.2 t a.pos)
  have h₂ := V.origin_key R fit' σ z loc j t (station_origin V.post _ _ j.val j.property.2 t b.pos)
  exact h₁.trans ((congrArg₂ (fun q l => oldKey R S q l t) hb hl).trans h₂.symm)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Local equality of contracted reset tables -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {Q : Relation U V} {k n e e' : ℕ}

local notation "d" => U.result R fit
local notation "d'" => V.result R fit'
local notation "b" => U.station R fit σ v loc
local notation "b'" => V.station R fit' σ z loc

private def renameBits (f : U.Unseen R fit σ v loc ≃ V.Unseen R fit' σ z loc) :
    (Inner d b → Bool) ≃ (Inner d' b' → Bool) :=
  (f.prodCongr (.refl _)).arrowCongr (.refl _)

private theorem tape_eq (f : U.Unseen R fit σ v loc ≃ V.Unseen R fit' σ z loc)
    (hf : ∀ t, V.hiddenKey R fit' σ z loc (f t) = U.hiddenKey R fit σ v loc t)
    (s : U.Seen R fit σ v loc ↪ B e) (s' : V.Seen R fit' σ z loc ↪ B e')
    (x : B e → ℕ → Bool) (y : B e' → ℕ → Bool)
    (he : ∀ i j, U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j → ∀ l, x (s i) l = y (s' j) l)
    (t : Inner d b → Bool) :
    Reads (tape U.post d b s x t) (tape V.post d' b' s' y (renameBits f t)) := by
  rintro (i|i) (j|j) h a a' ha
  · exact (he i j h a.val).trans (congrArg (y (s' j)) ha)
  · exact (distinct_keys i j h).elim
  · exact (distinct_keys j i h.symm).elim
  · have hj := V.hidden_inj R fit' σ z loc ((hf i).trans h)
    change t (i, a) = t (f.symm j, a')
    rw [← hj, Equiv.symm_apply_apply, Fin.ext ha]

/-- Matched input patches yield exactly the same table for all
assignments agreeing at their named exterior ports. -/
theorem Region.eval (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
    (ht : U.Tags V σ v z)
    (hu : ∀ t, U.G.diagram.arity t = 0 → ∀ x, Transcript.sample (U.G.diagram.table t) x = 1)
    (hv : ∀ t, V.G.diagram.arity t = 0 → ∀ x, Transcript.sample (V.G.diagram.table t) x = 1)
    (s : U.Seen R fit σ v loc ↪ B e) (s' : V.Seen R fit' σ z loc ↪ B e')
    (x : B e → ℕ → Bool) (y : B e' → ℕ → Bool)
    (he : ∀ i j, U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j → ∀ l, x (s i) l = y (s' j) l) :
    localEval U.post d b s x = localEval V.post d' b' s' y := by
  obtain ⟨f, hf⟩ := p.hidden (fit := fit) (fit' := fit') (loc := loc) hk hr
  obtain ⟨g, hg⟩ := (p.toSurvey.agree (by omega) hr).actors (fit := fit) (fit' := fit') (loc := loc) ht
  rw [eval_formula _ _ _ hu, eval_formula _ _ _ hv]
  apply Fintype.sum_equiv (renameBits f)
  intro t
  have H := tape_eq f hf s s' x y he t
  apply congrArg₂ (· * ·) _ (p.created hk hr H)
  exact Fintype.prod_equiv g _ _ (fun i => H.previous ht i (g i) (hg i).symm)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # A common numbering of all visible spans at a reset station -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
  (Z : Scheme F)

def visibleName (v : U.At R fit) : Visible U.post (U.result R fit) v ↪ PortId R h :=
  ⟨fun j => U.portKey R fit v (.inl j), (U.portKey_injective R fit v).comp Sum.inl_injective⟩

def Room := ∀ v, Fintype.card (Visible U.post (U.result R fit) v) ≤ 2 ^ Z.e

def allocate (host : (U.result R fit).vertex ↪ B Z.m) (block : Cell a ↪ B Z.h)
    (index : (U.result R fit).vertex → (U.result R fit).vertex → B Z.d)
    (room : U.Room R fit Z) : Allocation U.post (U.result R fit) Z where
  host := host
  block := block
  index := index
  seat v := rank (U.visibleName R fit v) (room v)

variable {U V R fit Z}

def Ranked (A : Allocation U.post (U.result R fit) Z) :=
  ∀ v, A.seat v = rank (U.visibleName R fit v) (by simpa using Fintype.card_le_of_embedding (A.seat v))

variable {fit' : V.Fits R c} {Q : Relation U V} {σ : Cell a} {k n : ℕ}
  {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}
  {A : Allocation U.post (U.result R fit) Z} {A' : Allocation V.post (V.result R fit') Z}
  (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
  (ht : U.Tags V σ v z) (ha : Ranked A) (hb : Ranked A')

include p hk hr ht ha hb in
theorem Region.seat {i : U.Seen R fit σ v loc} {j : V.Seen R fit' σ z loc}
    (he : U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j) :
    A.seat _ i = A'.seat _ j := by
  obtain ⟨e, he'⟩ := p.visible (fit := fit) (fit' := fit') (loc := loc) hk hr ht
  rw [ha, hb]
  apply rank_eq _ _ he
  · exact fun i => ⟨e i, (he' i).1.symm⟩
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨i, (he' i).1⟩

variable {s : (U.result R fit).Survivors} {r : (V.result R fit').Survivors} {b : Bool}

theorem end_site (s : (U.result R fit).Survivors) (b : Bool) :
    (U.place R fit).symm (U.rawPlace R fit s.val b) = whereAt U.post (U.result R fit) (.inr (s, b)) :=
  (U.place R fit).symm_apply_apply _

include p hk hr ht ha hb in
theorem Region.unit_seat
    (hs : U.rawPlace R fit s.val b = (σ, v, loc)) (hr' : V.rawPlace R fit' r.val b = (σ, z, loc))
    (he : U.rawKey R s.val b = V.rawKey R r.val b) : A.unitSeat s b = A'.unitSeat r b := by
  let i : U.Seen R fit σ v loc := ⟨.inr (s, b), raw_at.mpr hs⟩
  let j : V.Seen R fit' σ z loc := ⟨.inr (r, b), raw_at.mpr hr'⟩
  have eq : U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j :=
    congrArg (PortId.line true b) he
  exact (A.slot_eq _ i).trans ((p.seat hk hr ht ha hb eq).trans (A'.slot_eq _ j).symm)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # The peer address of a surviving span after a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S Z : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} (A : Allocation U.post (U.result R fit) Z)
  (A' : Allocation V.post (V.result R fit') Z)
  (Q : Relation U V) (σ : Cell a) (v : U.G.V) (z : V.G.V)

def IndexAgrees : Prop :=
  ∀ v' z', Q 1 v' z' → ∀ loc loc',
    A.index (U.station R fit σ v loc).2 (U.station R fit σ v' loc').2 =
    A'.index (V.station R fit' σ z loc).2 (V.station R fit' σ z' loc').2

variable {A A' Q σ v z} {loc : Coord R h a Δ} {n : ℕ}
  (p : Region U V σ Q n) (hk : (h - a) + 4 ≤ n) (hr : Q 0 v z)
  (ht : ∀ i j, Q 1 i j → U.Tags V σ i j) (ha : Ranked A) (hb : Ranked A')
  (hi : IndexAgrees A A' Q σ v z)
  {s : (U.result R fit).Survivors} {r : (V.result R fit').Survivors} {b : Bool}

theorem station_end (hs : U.rawPlace R fit s.val b = (σ, v, loc)) :
    (U.station R fit σ v loc).2 = Allocation.endHost (q := U.result R fit) s b := by
  rw [station, ← hs, end_site]
  rfl

include p hk hr ht ha hb hi in
theorem Region.link
    (hs : U.rawPlace R fit s.val b = (σ, v, loc)) (hr' : V.rawPlace R fit' r.val b = (σ, z, loc))
    (he : U.rawKey R s.val b = V.rawKey R r.val b) :
    A.unitSeat s (!b) = A'.unitSeat r (!b) ∧
    A.index (Allocation.endHost (q := U.result R fit) s b) (Allocation.endHost (q := U.result R fit) s (!b)) =
    A'.index (Allocation.endHost (q := V.result R fit') r b) (Allocation.endHost (q := V.result R fit') r (!b)) := by
  have hh := p.raw_pair (k := 0) (by omega) hr hs hr' he
  let x := U.rawPlace R fit s.val (!b)
  let y := V.rawPlace R fit' r.val (!b)
  have hx : U.rawPlace R fit s.val (!b) = (σ, x.2.1, x.2.2) := Prod.ext (hh.group _) rfl
  have hy : V.rawPlace R fit' r.val (!b) = (σ, y.2.1, x.2.2) :=
    Prod.ext (hh.group' _) (Prod.ext rfl (hh.coord _).symm)
  have heq : Q 1 x.2.1 y.2.1 := hh.host (!b)
  refine ⟨p.unit_seat (by omega) heq (ht _ _ heq) ha hb hx hy (hh.key _), ?_⟩
  rw [← station_end hs, ← station_end hx, ← station_end hr', ← station_end hy]
  exact hi _ _ heq loc x.2.2

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Both the header and the exterior return pointer are local -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring BatchDescent.Trail
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {e cap m d : ℕ}
  {b : Book S u e cap}
  (A : Allocation U.post (U.result R fit) (b.scheme m d a))
  (A' : Allocation V.post (V.result R fit') (b.scheme m d a))
  (Q : Relation U V) (σ : Cell a) (v : U.G.V) (z : V.G.V) (n : ℕ)

structure Corresponds : Prop where
  region : Region U V σ Q n
  depth : h - a + 4 ≤ n
  root : Q 0 v z
  tags : ∀ i j, Q 1 i j → U.Tags V σ i j
  block : U.post.block = V.post.block
  left : Ranked A
  right : Ranked A'
  index : IndexAgrees A A' Q σ v z

namespace Corresponds
variable {A A' Q σ v z n} (p : Corresponds A A' Q σ v z n) {loc : Coord R h a Δ}
  {i : U.Seen R fit σ v loc} {j : V.Seen R fit' σ z loc}
include p

theorem at_root : U.Tags V σ v z := p.tags _ _ (p.region.widen (by omega) p.root)

theorem seat (he : U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j) :
    A.seat _ i = A'.seat _ j :=
  p.region.seat (k := 0) (by have := p.depth; omega) p.root p.at_root p.left p.right he

theorem header (he : U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j)
    (hw : visibleWidth U.post (U.result R fit) i.val = visibleWidth V.post (V.result R fit') j.val) :
    A.header (b.size U.post (U.result R fit)) i.val = A'.header (b.size V.post (V.result R fit')) j.val ∧
    facePointer U.post (U.result R fit) i.val = facePointer V.post (V.result R fit') j.val := by
  have hb := congrArg b.put hw
  change b.size _ _ i.val = b.size _ _ j.val at hb
  rcases i with ⟨s|⟨s, t⟩, hs⟩ <;> rcases j with ⟨r|⟨r, t'⟩, hr⟩
  · obtain ⟨hx, hy⟩ := PortId.border.inj he
    have hy := Fin.ext hy
    obtain ⟨hg, hv⟩ := owner_here hs
    obtain ⟨_, hz⟩ := owner_here hr
    have hdr : S.direction U.r (U.post.vertex s.val.1, s.val.2) =
        S.direction V.r (V.post.vertex r.val.1, r.val.2) := by
      rw [U.post.vertex_eq, V.post.vertex_eq]
      change (U.pat _ _).direction 0 _ = (V.pat _ _).direction 0 _
      rw [hv, hz, ← hx, hy]
      unfold pat
      rw [p.at_root _ hg]
    constructor
    · simp only [Allocation.header, hdr, hb]
    · simp only [facePointer, stub, U.post.vertex_eq, V.post.vertex_eq, p.block, hx, hy]
  · cases he
  · cases he
  · obtain ⟨_, rfl, hn⟩ := PortId.line.inj he
    obtain ⟨hseat, hindex⟩ := p.region.link p.depth p.root p.tags p.left p.right p.index
      (raw_at.mp hs) (raw_at.mp hr) hn
    exact ⟨by simp only [Allocation.header, hb, hseat, hindex], rfl⟩

end Corresponds
end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Serializing matched local fields and pointers -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring BatchDescent.Trail
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {e cap m d : ℕ}
  {b : Book S u e cap}
  (A : Allocation U.post (U.result R fit) (b.scheme m d a))
  (A' : Allocation V.post (V.result R fit') (b.scheme m d a))

private theorem span_at (x : U.At R fit) (j : Visible U.post (U.result R fit) x) :
    A.span j.val = (A.vertex x, A.seat x j) :=
  Prod.ext (congrArg A.vertex j.property) (A.slot_eq _ j)

private theorem unused_at (x : U.At R fit) {s : B e} (hs : s ∉ Set.range (A.seat x)) :
    (A.vertex x, s) ∉ Set.range A.span := by
  rintro ⟨j, he⟩
  have hv : whereAt U.post (U.result R fit) j = x := A.vertex.injective (Prod.mk.inj he).1
  exact hs ⟨⟨j, hv⟩, (A.slot_eq x ⟨j, hv⟩).symm.trans (Prod.mk.inj he).2⟩

variable (parent : B m → B S.m)

def localPointers (x : U.At R fit) := (A.move parent).commands (A.host x.2) (A.block x.1)

variable {A A'} {Q : Relation U V} {σ : Cell a} {v : U.G.V} {z : V.G.V} {n : ℕ}
  (p : Corresponds A A' Q σ v z n) (loc : Coord R h a Δ)
local notation "src" => U.station R fit σ v loc
local notation "dst" => V.station R fit' σ z loc

include p in
private theorem slot_value (s : B e) :
    A.fields (b.size _ _) src s = A'.fields (b.size _ _) dst s ∧
    (A.move parent).read (A.vertex src, s) = (A'.move parent).read (A'.vertex dst, s) := by
  obtain ⟨f, hf⟩ := p.region.visible (k := 0) (fit := fit) (fit' := fit') (loc := loc)
    (by have := p.depth; omega) p.root p.at_root
  have hs (i) : A.seat src i = A'.seat dst (f i) := p.seat (hf i).1.symm
  by_cases h : s ∈ Set.range (A.seat src)
  · obtain ⟨i, rfl⟩ := h
    obtain ⟨hh, hp⟩ := p.header (hf i).1.symm (hf i).2.symm
    constructor
    · rw [Allocation.fields, Allocation.fields, (A.seat _).injective.extend_apply, hs,
        (A'.seat _).injective.extend_apply]
      exact hh
    · rw [← span_at, Allocation.read_span, hs, ← span_at, Allocation.read_span]
      exact hp
  have h' : s ∉ Set.range (A'.seat dst) := by
    rintro ⟨j, rfl⟩
    exact h ⟨f.symm j, by rw [hs, f.apply_symm_apply]⟩
  constructor
  · rw [Allocation.fields, Allocation.fields, Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h']
  · rw [A.read_idle _ _ (unused_at A _ h), A'.read_idle _ _ (unused_at A' _ h')]

include p in
theorem Corresponds.pointers : localPointers A parent src = localPointers A' parent dst := by
  funext j s
  have : j = 0 := Fin.eq_zero _
  subst j
  exact congrArg (point S) (slot_value parent p loc s).2

include p in
theorem Corresponds.tag (nav nav' : B m → B d → B m)
    (payload : b.data A src = b.data A' dst) :
    (b.output A nav (A.host (src).2)).2 (A.block (src).1) =
      (b.output A' nav' (A'.host (dst).2)).2 (A'.block (dst).1) := by
  change (Post.record d e b.d (.addr cap)).serial
    (A.records _ _ (A.vertex src).1 (A.vertex src).2.1) =
    (Post.record d e b.d (.addr cap)).serial (A'.records _ _ (A'.vertex dst).1 (A'.vertex dst).2.1)
  rw [Allocation.record_at, Allocation.record_at]
  have hh := funext fun s => (slot_value (fun _ => 0) p loc s).1
  simp only [Allocation.localRecord, hh, payload]

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # The output template shared by all branches of a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Packing History

variable {F : Type} [Field F] [Fintype F] {Y l u e cap : ℕ}

abbrev resetTarget (T : Template F) (b : Reset.Book T.scheme u e cap) (M : Meter)
    (m d a : ℕ) : Template F where
  scheme := b.scheme m d a
  count := M.count
  load := M.load
  park := M.park
  past := M.past
  order := Post.order d e b.d cap
  full := T.full

abbrev reset (T : Template F) (P : Rotor F Y l) (Δ D a : ℕ)
    (b : Reset.Book T.scheme u e cap) (M : Meter) : Template F :=
  T.resetTarget b M (T.scheme.m + Reset.Child.extra P Δ (T.scheme.h - a))
    (Reset.Child.width D Y T.full) a

end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-! # Combining local reset histories and the common graph header -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup A.scheme A.scheme.h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) {e cap : ℕ} (b : Book A.scheme u e cap) (M : Template.Meter)

variable {mx dx : ℕ}
local notation "E" => (A.resetTarget b M mx dx a)

abbrev Layout (mx dx : ℕ) := Allocation U.post (U.result R fit) (b.scheme mx dx a)

variable {U R fit b} (L : U.Layout R fit b mx dx) (g : (Child.Graph mx dx).obj)

theorem hop (h : Child.Describes (m := mx) (d := dx) A.full (U.graph R fit) L.host L.index g)
    (i : (U.result R fit).Survivors) (t : Bool) :
    let src := Allocation.endHost (q := U.result R fit) i t
    let dst := Allocation.endHost (q := U.result R fit) i (!t)
    g.1 (L.host src) (L.index src dst) = L.host dst := by
  apply h.hop
  cases t
  · exact (U.graph R fit).edge i
  · exact (U.graph R fit).cs _ _ ((U.graph R fit).edge i)

def counters (i : B mx) (j : B a) : B M.count :=
  Function.extend L.host (fun v => M.read (U.graph R fit) (v, (cellIndex a).symm j)) (fun _ => 0) i

def printed : (E).format.obj :=
  (b.output (m := mx) (d := dx) (h' := a) L g.1, fun i => ((g.2 i).1, (g.2 i).2, counters M L i))

theorem printed_header : Tile.header E (printed M L g) = g := rfl

theorem counter_at (v : (U.graph R fit).V) (i : Cell a) :
    (E).counter (printed M L g) (L.host v) (cellIndex a i) = M.read (U.graph R fit) (v, i) := by
  change counters M L _ _ = _
  refine (L.host.injective.extend_apply _ _ _).trans ?_
  exact congrArg (fun j => M.read (U.graph R fit) (v, j)) ((cellIndex a).symm_apply_apply i)

def outputEncodes (H : b.Ready (m := mx) (d := dx) (h' := a) L g.1) (blk : L.block = (cellIndex a).toEmbedding)
    (head : Child.Describes (m := mx) (d := dx) A.full (U.graph R fit) L.host L.index g)
    (meter : M.Valid (U.graph R fit)) :
    (E).Encodes (printed M L g) (U.graph R fit) where
  post := H.posting
  block i := congrArg (fun f => f i) blk
  live := head.live
  frozen := head.frozen
  closed := head.closed
  reciprocal := head.reciprocal
  edge := head.edge
  core := head.core
  load v i := by
    change M.load ((E).counter _ (L.host v) (L.block i)) = _
    rw [blk, Equiv.toEmbedding_apply, counter_at]
    exact (meter (v, i)).1
  park v i := by
    change M.park ((E).counter _ (L.host v) (L.block i)) = _
    rw [blk, Equiv.toEmbedding_apply, counter_at]
    exact (meter (v, i)).2.1
  past v i := by
    change M.past ((E).counter _ (L.host v) (L.block i)) = _
    rw [blk, Equiv.toEmbedding_apply, counter_at]
    exact (meter (v, i)).2.2

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # The static parent of each reset station -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] (A : Template F) {u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U : Setup A.scheme A.scheme.h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {e cap t d : ℕ} {b : Book A.scheme u e cap}
  (L : U.Layout R fit b (A.scheme.m + t) d) (locate : Coord R A.scheme.h a Δ ↪ B t)

structure Placed : Prop where
  block : L.block = (cellIndex a).toEmbedding
  host : ∀ σ v loc, L.host (U.station R fit σ v loc).2 =
    (Match.rowIndex A.scheme.m t).symm (U.post.host v, locate loc)

abbrev parent (t : ℕ) (j : B (A.scheme.m + t)) := (Match.rowIndex A.scheme.m t j).1

variable {A L locate} (p : Placed A L locate)

omit [Fintype F] in
theorem station_owner (U : Setup A.scheme A.scheme.h u a Δ D Y w B') (R : Rotor F Y w)
    (fit : U.Fits R c) (σ : Cell a) (v : U.G.V) (loc : Coord R A.scheme.h a Δ) :
    (U.result R fit).origin (U.station R fit σ v loc).2 = v := by
  cases loc <;> rfl

include p in
theorem Placed.parent (w : (U.result R fit).vertex) :
    parent A t (L.host w) = U.post.host ((U.result R fit).origin w) := by
  obtain ⟨⟨σ, v, loc⟩, he⟩ := (U.place R fit).symm.surjective (0, w)
  have hw : (U.station R fit σ v loc).2 = w := congrArg Prod.snd he
  rw [← hw, p.host, station_owner]
  exact congrArg Prod.fst ((Match.rowIndex _ _).apply_symm_apply _)

include p in
theorem Placed.live (v : B A.scheme.m) (s : B t) :
    (Match.rowIndex _ _).symm (v, s) ∈ Set.range L.host ↔
      v ∈ Set.range U.post.host ∧ s ∈ Set.range locate := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨⟨σ, z, loc⟩, he⟩ := (U.place R fit).symm.surjective (0, w)
    have hz : (U.station R fit σ z loc).2 = w := congrArg Prod.snd he
    rw [← hz, p.host] at hw
    obtain ⟨hv, hs⟩ := Prod.mk.inj ((Match.rowIndex _ _).symm.injective hw)
    exact ⟨⟨z, hv⟩, ⟨loc, hs⟩⟩
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact ⟨(U.station R fit 0 i j).2, p.host ..⟩

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Placing the reset hardware and successively numbering its spans -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] (U : Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : U.Fits R cost)
  {e cap d : ℕ} (b : Book A.scheme u e cap)
local notation "t" => (Child.extra R Δ (A.scheme.h - a))
local notation "mx" => (A.scheme.m + t)
variable (index : (U.graph R fit).V → (U.graph R fit).V → B d)
    (room : U.Room R fit (b.scheme (A.scheme.m + Child.extra R Δ (A.scheme.h - a)) d a))

def arrange : U.Layout R fit b mx d :=
  U.allocate R fit (b.scheme mx d a) (U.host R fit) (cellIndex a).toEmbedding index room

omit [Fintype F] in
theorem station_parts (σ : Cell a) (v : U.G.V) (loc : Coord R A.scheme.h a Δ) :
    U.parts R fit (U.station R fit σ v loc).2 = (v, loc) :=
  (U.parts R fit).apply_symm_apply _

theorem arrange_placed : Placed A (U.arrange R fit b index room) (Child.code R Δ (A.scheme.h - a)) := by
  refine ⟨rfl, fun σ v loc => ?_⟩
  change U.host R fit _ = _
  exact congrArg (fun x => (Match.rowIndex _ _).symm
    (U.post.host x.1, Child.code R Δ (A.scheme.h - a) x.2)) (station_parts U R fit σ v loc)

theorem arrange_ranked : Ranked (U.arrange R fit b index room) := fun _ => rfl

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end
