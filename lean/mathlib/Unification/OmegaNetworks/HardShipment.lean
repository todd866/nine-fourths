-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardSupplies

/-! # Uniqueness of the moved span corresponding to a given old span -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}

namespace Scheme.Posting
variable {S : Scheme F} {w : S.format.obj} (p : S.Posting w G)

theorem end_zero (j : G.diagram.End) : (p.toSeating.ends j).1.1.2.2 = 0 := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.diagram.portEquiv.surjective j
  rw [p.toSeating.ends_at]
  exact congrArg (fun x => x.2.2) (p.vertex_eq v)

theorem boundary_zero (j : slots x ⊕ slots y) : (p.toPresentation.boundary j).val.1.1.2.2 = 0 := by
  cases j <;> exact p.end_zero _

end Scheme.Posting

namespace Attachment.Relocation.Moves
variable [Fintype T] {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "U" => A.transport Y k
local notation "Sp" => Scheme.Span (scheme U)
local notation "src" => q.core.post.toPresentation.boundary
local notation "dst" => p.post.toPresentation.boundary

include h move in
private theorem previous_cases {j : Sp} {w : A.scheme.Span} (he : R.previous r M j = some w) :
    (∃ i, j = (U).fromCore (dst i).val.1 ∧ w = A.fromCore (src i).val.1) ∨
    (∃ t l, j = (frozen p slot t, A.outer Y l) ∧ w = (q.pres.vertex (.inr t), l)) := by
  rcases j with ⟨⟨v, c, d⟩, z⟩
  by_cases hd : d = 0
  · subst d
    simp only [previous, ↓reduceIte] at he
    by_cases hz : z ∈ Set.range (A.inner Y)
    · obtain ⟨l, rfl⟩ := hz
      rw [(A.inner Y).injective.extend_apply] at he
      let x : Y.scheme.Span := ((v, c, 0), l)
      have hx : (M.read x).isSome := by
        by_contra! hn
        have he' : (M.previous x).map A.fromCore = some w := he
        cases hm : M.read x <;> simp [Trail.Move.previous, hm] at he' hn
      obtain ⟨i, hi⟩ := move.active _ hx
      change (M.previous x).map A.fromCore = some w at he
      rw [← hi, (move.mapped i).1] at he
      exact .inl ⟨i, congrArg (U).fromCore hi.symm, (Option.some.inj he).symm⟩
    · rw [Function.extend_apply' _ _ _ hz] at he
      cases he
  · simp only [previous, ite_eq_right hd] at he
    by_cases hz : z ∈ Set.range (A.outer Y)
    · obtain ⟨l, rfl⟩ := hz
      rw [(A.outer Y).injective.extend_apply] at he
      obtain ⟨i, hi, hw⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨t, rfl⟩ := R.active q _ _ hi
      exact .inr ⟨t, l, Prod.ext ((R.kept_iff q p slot h _ t).mp hi) rfl, hw.symm⟩
    · rw [Function.extend_apply' _ _ _ hz] at he
      cases he

private theorem separate (t : T) (l : B A.e) (x : D.scheme.Span) :
    (q.pres.vertex (.inr t), l) ≠ A.fromCore x := by
  rw [q.frozen]
  exact fun he => q.positive t (congrArg (fun y => y.1.2.2) he)

include h move in
theorem previous_inner (i : slots x ⊕ slots y) (j : Sp) :
    R.previous r M j = some (A.fromCore (src i).val.1) ↔ j = (U).fromCore (dst i).val.1 := by
  constructor
  · intro he
    rcases h.previous_cases move he with ⟨u, rfl, hu⟩ | ⟨t, l, _, ht⟩
    · have hs : (src i).val.1 = (src u).val.1 := by
        have h₁ := congrArg (fun t => t.1.1) hu
        have h₂ := congrArg (fun t => t.1.2.1) hu
        have h₃ := (q.core.post.boundary_zero i).trans (q.core.post.boundary_zero u).symm
        exact Prod.ext (Prod.ext h₁ (Prod.ext h₂ h₃)) (A.coreSpan.injective (congrArg Prod.snd hu))
      exact congrArg (U).fromCore (move.same hs).symm
    · exact (separate t l _ ht.symm).elim
  · rintro rfl
    rw [R.previous_core _ _ _ (p.post.boundary_zero i), (move.mapped i).1]
    rfl

include h move in
theorem previous_outer (t : T) (l : B A.e) (j : Sp) :
    R.previous r M j = some (q.pres.vertex (.inr t), l) ↔ j = (frozen p slot t, A.outer Y l) := by
  constructor
  · intro he
    rcases h.previous_cases move he with ⟨i, _, hi⟩ | ⟨w, z, rfl, eqw⟩
    · exact (separate t l _ hi).elim
    · obtain ⟨hv, rfl⟩ := Prod.mk.inj eqw
      rw [Sum.inr.inj (q.pres.vertex.injective hv)]
  · rintro rfl
    rw [R.previous_frozen r M (frozen p slot t) l (h.positive t), h.kept_at]
    rfl

end Attachment.Relocation.Moves
end Unification.OmegaNetworks.Assembly
end

/-! # Reading the old peer through canonical neighboring stations -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}

namespace Relocation
variable {live : B Y.scheme.m → B Y.scheme.h → Bool} {M : Trail.Move D.scheme Y.scheme m}
local notation "U" => A.transport Y k
local notation "W" => scheme U
local notation "edges" => R.links r s M
local notation "out" => rows U (R.write r s live edges)

theorem peer_pin (j : (W).Pin out) :
    (W).peer out j.1 = (edges j.1).2.map (resolve s j.1.1) := by
  rw [peer_at, ite_eq_left (Nat.zero_lt_of_lt j.2.isLt)]

def Hops (s : Y.format.obj) (j l : (W).Span) : Prop := ∃ i, resolve s j.1 i = l

private theorem hops (full : Y.full = true) (c t : H.V × Cell Y.scheme.h) (ht : t.1 ∈ H.N c.1)
    (eq : c.2 = t.2) {j l : (W).Span}
    (hj : (j.1.1, j.1.2.1) = (p.post.host c.1, p.post.block c.2))
    (hl : (l.1.1, l.1.2.1) = (p.post.host t.1, p.post.block t.2)) : Hops s j l := by
  have hn : t.1 ∈ Y.adj H c.1 := by simpa only [Template.adj, full, ↓reduceIte] using ht
  obtain ⟨n, he, _⟩ := (p.edge _ _).mp hn
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hj
  obtain ⟨h₃, h₄⟩ := Prod.mk.inj hl
  refine ⟨(n, l.1.2.2, l.2), ?_⟩
  simp only [resolve, h₁, h₂, eq, he, ← h₃, ← h₄, Prod.mk.eta]

namespace Moves
variable (h : R.Moves q p slot) (ok : WriteActive p live)
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "seated" => h.seating ok edges
local notation "new" => Scheme.Seating.ends seated
local notation "old" => q.pres.toSeating.ends

include move in
theorem old_outer (i : Border.Ends a b x y) (j : (W).Span) :
    R.previous r M j = some (old (Z.outerEnd G.diagram i)).1 ↔ j = (new (Z.outerEnd H.diagram i)).1 := by
  rw [(h.outer_end ok edges i).1]
  have hw := q.outer_end i
  conv_lhs => rhs; arg 1; rw [← Prod.mk.eta (p := (old (Z.outerEnd G.diagram i)).1), hw]
  exact h.previous_outer move _ _ _

include move in
theorem old_inner (i : slots x ⊕ slots y) (j : (W).Span) :
    R.previous r M j = some (old (Z.coreEnd G.diagram (boundaryEnd G.diagram i))).1 ↔
      j = (new (Z.coreEnd H.diagram (boundaryEnd H.diagram i))).1 := by
  rw [(q.core_end _).1, (h.core_end ok edges _).1]
  have hh := h.previous_inner move i j
  cases i <;> exact hh

theorem tether_hops (full : Y.full = true) (i : slots x ⊕ slots y) :
    let c := (new (Z.coreEnd H.diagram (boundaryEnd H.diagram i))).1
    let t := (new (Z.outerEnd H.diagram (Border.other i))).1
    Hops s c t ∧ Hops s t c := by
  intro c t
  let v := H.units.place (portEnd H.diagram i)
  let w := H.park (L.tensor i)
  have hv : (c.1.1, c.1.2.1) = (p.post.host v.1, p.post.block v.2) := by
    have ht (j : H.diagram.End) : (p.post.toSeating.ends j).1.1 = p.post.vertex (H.diagram.station j) := by
      obtain ⟨⟨u, z⟩, rfl⟩ := H.diagram.portEquiv.surjective j
      rw [p.post.toSeating.ends_at, H.diagram.station_port]
      rfl
    unfold c
    rw [(h.core_end ok edges _).1]
    simp only [fromCore, ht, station_boundary, p.post.vertex_eq]
    rfl
  have hw : (t.1.1, t.1.2.1) = (p.post.host w.1, p.post.block w.2) := by
    unfold t
    rw [(h.outer_end ok edges _).1, Z.owner_other, ← q.tether]
    rfl
  obtain ⟨_, he, hn⟩ := H.tether i
  exact ⟨hops full v w hn he hv hw, hops full w v (H.ns _ _ hn) he.symm hw hv⟩

end Moves
end Relocation
end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Internal connections are read directly from the new core -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment.Relocation.Moves
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "U" => A.transport Y k
local notation "W" => scheme U
local notation "edges" => R.links r s M
local notation "out" => rows U (R.write r s live edges)
local notation "seated" => h.seating ok edges
local notation "new" => Scheme.Seating.ends seated
local notation "orig" => p.post.toSeating.ends

include move in
private theorem forward {i j : H.diagram.End}
    (hp : Y.scheme.Joins s.1 (orig i) (orig j)) :
    (W).Joins out (new (Z.coreEnd H.diagram i)) (new (Z.coreEnd H.diagram j)) ∧
      (W).direction out (new (Z.coreEnd H.diagram i)).1 = Y.scheme.direction s.1 (orig i).1 := by
  have hn : M.previous (orig i).1 = none := by
    cases he : M.read (orig i).1 with
    | none => rw [Trail.Move.previous, he]; rfl
    | some x =>
      obtain ⟨t, ht⟩ := move.active _ (show (M.read (orig i).1).isSome = true by rw [he]; rfl)
      have hh := (p.post.toPresentation.boundary t).property
      rw [ht, hp.1] at hh
      cases hh
  obtain ⟨hd, he⟩ := R.native r s M _ (p.post.end_zero i) hn
  have hi := h.core_end ok edges i
  have hj := h.core_end ok edges j
  refine ⟨⟨?_, hi.2.trans (hp.2.trans hj.2.symm)⟩, ?_⟩
  · rw [peer_pin, hi.1, hj.1, he, hp.1]
    rfl
  · rw [R.direction_at, hi.1]
    exact hd

include move in
theorem core_bond (j : H.diagram.E) :
    (seated).Bond (.inl (.inr (.inl j))) (.inr (.inr (.inl j))) := by
  have hp := p.post.internal j
  have a := h.forward ok move hp
  have b := h.forward ok move (hp.symm p.post.proper)
  have hd (t : Bool) : Y.scheme.direction s.1 (orig (cond t (.inr (.inr j)) (.inl (.inr j)))).1 = t := by
    obtain ⟨⟨i, l⟩, rfl⟩ := H.units.bits.symm.surjective j
    change Y.scheme.direction s.1 (orig (Scheme.endBit H i t l)).1 = t
    rw [(p.post.ordered i t l).1, p.post.dir]
  exact ⟨a.1, b.1, a.2.trans (hd false), b.2.trans (hd true)⟩

end Unification.OmegaNetworks.Assembly.Attachment.Relocation.Moves
end

/-!
# A compact code for transported attachment labels

The station mask determines where to read each old selector. Only
occupied frozen seats need space for selectors. The core selector,
station numbers, and link fields remain unchanged.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment

open Coloring Packing
open scoped Classical

variable {k N ℓ : ℕ}

private def seats (s : Finset (B k)) (h : s.card ≤ N) : s ↪ Fin N :=
  s.equivFin.toEmbedding.trans (Fin.castLEEmb h)

private def save (N : ℕ) (s : Finset (B k)) (f : B k → B ℓ) : Fin N → B ℓ :=
  if h : s.card ≤ N then Function.extend (seats s h) (fun i => f i.val) (fun _ => 0) else fun _ => 0

private def loadSeats (s : Finset (B k)) (f : Fin N → B ℓ) (i : B k) : B ℓ :=
  if h : s.card ≤ N ∧ i ∈ s then f (seats s h.1 ⟨i, h.2⟩) else 0

private theorem load_save (s : Finset (B k)) (f : B k → B ℓ) (h : s.card ≤ N)
    (hz : ∀ i ∉ s, f i = 0) (i : B k) : loadSeats s (save N s f) i = f i := by
  by_cases hi : i ∈ s
  · simp only [loadSeats, dite_eq_left (And.intro h hi), save, dite_eq_left h]
    exact (seats s h).injective.extend_apply _ _ _
  · simp [loadSeats, hi, hz i hi]

variable {F : Type} {D : Template F} (A : Attachment D) (Y : Template F) (k N : ℕ)

abbrev shortRecord :=
  Format.pair (.addr Y.scheme.ℓ) (.pair (Fmt.pi (fun _ : Fin N => Format.addr A.ℓ))
    (.vec k (.pair (.pair .bit (.addr A.k)) (.vec (A.spanBits Y) (A.contact Y k)))))

theorem short_width :
    (A.shortRecord Y k N).width = Y.scheme.ℓ + N * A.ℓ +
      2 ^ k * (1 + A.k + 2 ^ (A.spanBits Y) * (2 + Y.scheme.d + k + A.spanBits Y)) := by
  simp only [shortRecord, contact, endpoint, Format.width_pair, Format.width_addr,
    Format.width_vec, Fmt.width_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Format.width_bit]
  ring

private def storeRow (r : (A.record Y k).obj) : (A.shortRecord Y k N).obj :=
  (r.1, save N (occupiedSeats fun j => (r.2 j).1.1) (fun j => (r.2 j).1.2.1),
   fun j => (((r.2 j).1.1, (r.2 j).1.2.2), (r.2 j).2))

private def readRow (r : (A.shortRecord Y k N).obj) : (A.record Y k).obj :=
  (r.1, fun j => (((r.2.2 j).1.1, loadSeats (occupiedSeats fun j => (r.2.2 j).1.1) r.2.1 j,
    (r.2.2 j).1.2), (r.2.2 j).2))

def fitsRow (r : (A.record Y k).obj) : Prop :=
  let s := occupiedSeats fun j => (r.2 j).1.1
  s.card ≤ N ∧ ∀ j ∉ s, (r.2 j).1.2.1 = 0

private theorem read_store (r : (A.record Y k).obj) (h : A.fitsRow Y k N r) :
    A.readRow Y k N (A.storeRow Y k N r) = r := by
  refine Prod.ext rfl (funext fun j => Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl)
  exact load_save _ _ h.1 h.2 j

def writeShort :=
  (A.shortRecord Y k N).serial ∘ A.storeRow Y k N ∘ (A.record Y k).serial.symm

def readShort :=
  (A.record Y k).serial ∘ A.readRow Y k N ∘ (A.shortRecord Y k N).serial.symm

variable [Field F]

abbrev shrink : Attachment Y := (A.transport Y k).recode (A.shortRecord Y k N).width (A.readShort Y k N)

def shorten (r : (A.transport Y k).format.obj) : (A.shrink Y k N).format.obj :=
  (r.1, fun i j => A.writeShort Y k N (r.2 i j))

def Sparse (r : (A.transport Y k).format.obj) : Prop :=
  ∀ i j, A.fitsRow Y k N ((A.record Y k).serial.symm (r.2 i j))

variable {A Y k N} {r : (A.transport Y k).format.obj}

theorem Sparse.restore (h : A.Sparse Y k N r) :
    r.2 = fun i j => A.readShort Y k N ((A.shorten Y k N r).2 i j) := by
  funext i j
  simp only [shorten, readShort, writeShort, Function.comp_apply, Equiv.symm_apply_apply,
    read_store _ _ _ _ _ (h i j), Equiv.apply_symm_apply]

variable {T : Type} [Fintype T] {x y a b : Wire} {u : ℕ} {L : Fringe x y T}
  {G : HostNet F L Y.scheme.h u} {Z : Border F T a b x y}

def Encloses.shrink (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (A.shrink Y k N).Encloses (A.shorten Y k N r) G Z := q.recode h.restore

@[simp] theorem Encloses.shrink_core (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (q.shrink h).core = q.core := q.recode_core h.restore

@[simp] theorem Encloses.shrink_vertex (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (q.shrink h).pres.vertex = q.pres.vertex := q.recode_vertex h.restore

@[simp] theorem Encloses.shrink_slot (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (q.shrink h).slot = q.slot := q.recode_slot h.restore

theorem Relocation.sparse (R : A.Relocation Y k) {src : A.format.obj} {s : Y.format.obj}
    {live : B Y.scheme.m → B Y.scheme.h → Bool} {links : A.Links Y k}
    (q : (A.transport Y k).Encloses (R.write src s live links) G Z)
    {δ : ℝ} (hd : 0 < δ) (charge : ∀ t, δ ≤ L.scale * L.charge t)
    (bound : ∀ v i, G.load v i ≤ (N : ℝ) * δ) :
    A.Sparse Y k N (R.write src s live links) := by
  intro i j
  refine ⟨q.slot_count hd charge bound i j, ?_⟩
  simp only [write, Equiv.symm_apply_apply, localRecord]
  intro t ht
  change (R.origin src live (i, j, t)).2.1 = 0
  by_cases hzero : t = 0
  · simp [origin, hzero]
  have hoff : (R.origin src live (i, j, t)).1 ≠ true := by
    intro h
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero, h⟩)
  unfold origin at hoff ⊢
  cases he : R.kept src (i, j, t) <;> simp [hzero, he] at hoff ⊢

namespace Data
variable (s : (A.transport Y k).Data a b u) (h : A.Sparse Y k N s.raw)

def shrink : (A.shrink Y k N).Data a b u :=
  ⟨s.T, s.a, s.b, s.L, s.G, s.Z, A.shorten Y k N s.raw, s.q.shrink h⟩

theorem shrink_fits {t : ℕ} (fit : s.Fits t) : (s.shrink h).Fits t :=
  recode_fits h.restore fit

theorem shrink_data {t : ℕ} (fit : s.Fits t) (i : Val a) (j : Val b) :
    (s.shrink h).data (s.shrink_fits h fit) i j = s.data fit i j :=
  s.q.recode_store h.restore fit i j

end Data
end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # One common label-compression table for a whole frame -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment

open Coloring

variable {F : Type} [Field F] {D : Template F}
  (A : Attachment D) (Y : Template F) (k N : ℕ)

def shrinkWidth := (A.transport Y k).ℓ + (A.shrink Y k N).ℓ

def shrinkGate :=
  weightTable (A := .addr (A.transport Y k).ℓ) (D := .addr (A.shrink Y k N).ℓ)
    (A.writeShort Y k N) (fun _ => (1 : F))

theorem shrink_arity : wd (A.shrinkGate Y k N).1 + wd (A.shrinkGate Y k N).2.1 = A.shrinkWidth Y k N := by
  simp only [shrinkGate, shrinkWidth, weightTable, lookup, wd_word, Format.width_addr]

def shortenCost :=
  4 * Y.format.width + 2 ^ Y.scheme.m * (2 ^ Y.scheme.h * (1 + A.shrinkWidth Y k N))

def shrinkCost (x y : Wire) (height : ℕ) :=
  A.shortenCost Y k N + 4 * (payload x y height Y.scheme.m).width

variable {A Y k N} {u v : ℕ} {L : Set (Table F)}
  (hu : 3 ≤ u) (hf : A.shrinkWidth Y k N ≤ u) (hl : A.shrinkGate Y k N ∈ L)

include hu hf hl

theorem shorten_net : Map F u L (A.transport Y k).format (A.shrink Y k N).format
    (A.shorten Y k N) (A.shortenCost Y k N) := by
  let X := Format.addr (A.transport Y k).ℓ
  let W := Format.addr (A.shrink Y k N).ℓ
  have he : X.width + W.width = A.shrinkWidth Y k N := by
    rw [Format.width_addr, Format.width_addr]
    rfl
  have row : Map F u L X W (A.writeShort Y k N) (1 + A.shrinkWidth Y k N) := by
    rw [← he, ← add_assoc]
    exact Kernel.lookup (he.le.trans hf) hl
  have codes := Map.vec (t := Y.scheme.m) _ (fun _ => Map.vec (t := Y.scheme.h) _ (fun _ => row))
  exact (Map.circuit hu (Circuit.id F Y.format)).par codes

/-- The payload stays in its original order and the diagram is unchanged. -/
theorem shrink_frames {x y : Wire} {height : ℕ}
    {P : (A.transport Y k).Data x y v → Prop} {Q : (A.shrink Y k N).Data x y v → Prop}
    (hs : ∀ s, P s → A.Sparse Y k N s.raw)
    (hq : ∀ s (h : P s), Q (s.shrink (hs s h))) :
    Transforms F u L ((A.transport Y k).frame x y v height P) ((A.shrink Y k N).frame x y v height Q)
      (A.shrinkCost Y k N x y height) := by
  let X := (A.transport Y k).frame x y v height P
  let W := (A.shrink Y k N).frame x y v height Q
  let send (s : X.state) : W.state :=
    ⟨s.val.shrink (hs s.val s.property.1), hq s.val s.property.1,
      s.val.shrink_fits (hs s.val s.property.1) s.property.2⟩
  have net := (shorten_net hu hf hl).par (Map.circuit hu (Circuit.id F (payload x y height Y.scheme.m)))
  refine Transforms.of_map _ send net (fun _ => rfl) (fun s i j => Prod.ext rfl ?_)
  exact (s.val.shrink_data (hs s.val s.property.1) s.property.2 i j).symm

end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Locating the predecessor of a span using only short indices -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) {k p : ℕ}

structure Source (p : ℕ) where
  hop : B p
  block : B D.scheme.h
  seat : B A.k
  label : B A.ℓ

abbrev Key (p : ℕ) := A.Source p × B A.e

variable (self : B p) (x : (A.bundle Y k p).obj)

def frozen (j : B k) : Option (A.Source p) :=
  let w := x.1.2.2.2 j
  let z := x.2 (request Y k (.inr j))
  if w.1 = true ∧ A.live z w.2.2 = true ∧ w.2.2 ≠ 0 then some ⟨self, w.2.1, w.2.2, z⟩ else none

def coreKey (j : B Y.scheme.e) : Option (A.Key p) :=
  let w := x.1.2.2.1 j
  let z := x.2 (request Y k (.inl j))
  if w.1 then some (⟨w.2.1, w.2.2.1, 0, z⟩, A.coreSpan w.2.2.2.2) else none

def key (i : B k) (j : B (A.spanBits Y)) : Option (A.Key p) :=
  if i = 0 then Function.extend (A.inner Y) (A.coreKey x) (fun _ => none) j
  else Function.extend (A.outer Y) (fun t => (A.frozen self x i).map (fun s => (s, t))) (fun _ => none) j

def memberAt (i : B k) : A.member.obj :=
  if i = 0 then (x.1.2.1, 0, 0)
  else (A.frozen self x i).elim (false, 0, 0) (fun t => (true, t.label, t.seat))

namespace Query
variable {A} (q : Query A Y k p) (self : B p) (i : B Y.scheme.m) (j : B Y.scheme.h)

def relocate (o : A.Source p) : A.scheme.Vtx := (q.M.nav i o.hop, o.block, o.seat)

def name (w : A.Key p) : A.scheme.Span := (q.relocate i w.1, w.2)

def letter (j : A.scheme.Vtx) := q.old.2 j.1 j.2.1

local notation "X" => q.received self i j

theorem frozen_eq (hs : q.M.nav i self = q.R.parent i) (l : B k) :
    (A.frozen self X l).map (fun w => (q.relocate i w, w.label)) =
      (q.R.kept q.old (i, j, l)).map (fun v => (v, q.letter v)) := by
  have key : (X).1.2.2.2 l = A.tag (q.R.prev i j l) := rfl
  unfold frozen Relocation.kept Relocation.back
  rw [key]
  cases hw : q.R.prev i j l with
  | none => simp [tag]
  | some w =>
    rw [q.answer_slot self i j hs l w hw]
    simp only [tag, true_and, Option.map_some]
    by_cases h : A.live (q.old.2 (q.R.parent i) w.1) w.2 = true ∧ w.2 ≠ 0
    · simp [h.1, h.2, hs, relocate, letter]
      exact ⟨w.1, w.2, ⟨rfl, h⟩, rfl, rfl⟩
    · simp [h]
      exact fun u => not_ne_iff.mp (fun v => h ⟨u, v⟩)

theorem core_eq (l : B Y.scheme.e) :
    (A.coreKey X l).map (fun w => (q.name i w, w.1.label)) =
      ((q.M.previous ((i, j, 0), l)).map A.fromCore).map (fun w => (w, q.letter w.1)) := by
  have key : (X).1.2.2.1 l = Trail.point D.scheme (q.M.read ((i, j, 0), l)) := rfl
  unfold coreKey Trail.Move.previous
  rw [key]
  cases hw : q.M.read ((i, j, 0), l) with
  | none => rfl
  | some w => rw [q.answer_core self i j l w hw]; rfl

variable [Field F] (hs : q.M.nav i self = q.R.parent i)

include hs in
theorem key_eq (t : B k) (l : B (A.spanBits Y)) :
    (A.key self X t l).map (fun w => (q.name i w, w.1.label)) =
      (q.R.previous q.old q.M ((i, j, t), l)).map (fun w => (w, q.letter w.1)) := by
  unfold key Relocation.previous
  by_cases ht : t = 0
  · simp only [ht, ite_true]
    by_cases h : l ∈ Set.range (A.inner Y)
    · obtain ⟨v, rfl⟩ := h
      erw [(A.inner Y).injective.extend_apply, (A.inner Y).injective.extend_apply]
      exact q.core_eq self i j v
    · erw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]; rfl
  · simp only [ht, ite_false]
    by_cases h : l ∈ Set.range (A.outer Y)
    · obtain ⟨v, rfl⟩ := h
      erw [(A.outer Y).injective.extend_apply, (A.outer Y).injective.extend_apply]
      have hh := congrArg (Option.map (fun z : A.scheme.Vtx × B A.ℓ => ((z.1, v), z.2)))
        (q.frozen_eq self i j hs t)
      simp only [Option.map_map] at hh ⊢
      exact hh
    · erw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]; rfl

omit [Field F] in
include hs in
theorem member_eq (t : B k) : A.memberAt self X t = q.R.origin q.old q.active (i, j, t) := by
  unfold memberAt Relocation.origin
  by_cases ht : t = 0
  · rw [ite_eq_left ht, ite_eq_left ht]; rfl
  · rw [ite_eq_right ht, ite_eq_right ht]
    have hh := q.frozen_eq self i j hs t
    cases h : A.frozen self X t <;> cases h' : q.R.kept q.old (i, j, t)
    all_goals simp only [h, h', Option.map_none, Option.map_some, Option.some.injEq] at hh
    · rfl
    · cases hh
    · cases hh
    · exact congrArg (fun z : A.scheme.Vtx × B A.ℓ => (true, z.2, z.1.2.2)) hh

end Query
end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Inspecting endpoint labels without long host names in any block -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring
variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

abbrev Review := Inspect.Row D.scheme.d Y.scheme.d p (A.bundle Y k p)

variable {A Y k p}

def Query.review (q : A.Query Y k p) (self : B p) (i : B Y.scheme.m) (j : B Y.scheme.h) : (A.Review Y k p).obj :=
  (Alias.mask ((fun t => D.nav q.old.1 (q.M.nav i t)), (fun t => q.M.nav (Y.nav q.fresh i t))),
    q.received self i j, fun t => q.received self (Y.nav q.fresh i t) j)

end Unification.OmegaNetworks.Assembly.Attachment
end

/-!
# Identifying the remote tether endpoint

A shared Boolean mask compares the old host names. Block, seat
and span comparisons take place entirely on the short records.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Packing Coloring BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p : ℕ}
    (self : B p) (x : (A.Review Y k p).obj)

abbrev OldEnd (A : Attachment D) := B D.scheme.d × B A.k × B A.e

def detect (w : A.Source p) (dst : A.OldEnd) (t : (A.endpoint Y k).obj) : Bool :=
  match A.key self (x.2.2 t.1) t.2.1 t.2.2 with
  | none => false
  | some u => x.1 w.hop dst.1 t.1 u.1.hop && decide ((u.1.block, u.1.seat, u.2) = (w.block, dst.2))

def contactAt (v : B k) (j : B (A.spanBits Y)) : Bool × Option (A.endpoint Y k).obj :=
  match A.key self x.2.1 v j with
  | none =>
    let r := Y.scheme.decode x.2.1.1.1
    Function.extend (A.inner Y) (fun t =>
      (r.direction 0 t, (r.peer 0 t).map (fun p => (p.1, 0, A.inner Y p.2.2)))) (fun _ => (false, none)) j
  | some w =>
    let r := A.decode w.1.label
    (r.direction w.1.seat w.2, (r.peer w.1.seat w.2).bind (fun dst => Relocation.seek (detect self x w.1 dst)))

def rebuild : (A.record Y k).obj :=
  (x.2.1.1.1, fun j => (A.memberAt self x.2.1 j, fun l => A.point Y k (contactAt self x j l)))

namespace Query
variable (q : Query A Y k p) (self : B p) (hs : ∀ i, q.M.nav i self = q.R.parent i)
    (i : B Y.scheme.m) (j : B Y.scheme.h)

local notation "X" => q.review self i j
local notation "W" => q.received self i j

include hs in
theorem previous_eq (v : B k) (l : B (A.spanBits Y)) :
    q.R.previous q.old q.M ((i, j, v), l) = (A.key self W v l).map (q.name i) := by
  have h := congrArg (Option.map Prod.fst) (q.key_eq self i j (hs i) v l)
  simpa only [Option.map_map, Function.comp_def, Option.map_id'] using h.symm

def remote (w : A.Source p) (dst : A.OldEnd) : A.scheme.Span :=
  ((D.nav q.old.1 (q.M.nav i w.hop) dst.1, w.block, dst.2.1), dst.2.2)

include hs in
theorem detect_eq (w : A.Source p) (dst : A.OldEnd) (v : B k) (t : (A.endpoint Y k).obj) :
    detect self X w dst t =
      decide (q.R.previous q.old q.M (Relocation.resolve q.fresh (i, j, v) t) = some (q.remote i w dst)) := by
  unfold Relocation.resolve
  rw [q.previous_eq self hs]
  unfold detect review
  dsimp only
  cases A.key self (q.received self (Y.nav q.fresh i t.1) j) t.2.1 t.2.2 with
  | none => simp
  | some u =>
    obtain ⟨h, s, l⟩ := dst
    apply Bool.eq_iff_iff.mpr
    simp only [Alias.mask, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, Option.map_some,
      Option.some.injEq, name, relocate, remote]
    tauto

include hs in
theorem contact_eq (v : B k) (l : B (A.spanBits Y)) :
    contactAt self X v l = q.R.links q.old q.fresh q.M ((i, j, v), l) := by
  unfold contactAt Relocation.links
  have hk := q.key_eq self i j (hs i) v l
  have hr := q.previous_eq self hs i j v l
  rw [hr] at hk ⊢
  change (match A.key self W v l with | none => _ | some t => _) = _
  cases h : A.key self W v l with
  | none => rfl
  | some w =>
    simp only [h, Option.map_some, Option.some.injEq] at hk
    have hv : w.1.label = q.letter (q.name i w).1 := congrArg Prod.snd hk
    let r := A.decode w.1.label
    have hd : A.scheme.direction (A.rows q.old) (q.name i w) = r.direction w.1.seat w.2 :=
      congrArg (fun t => (A.decode t).direction w.1.seat w.2) hv.symm
    have hp : A.scheme.peer (A.rows q.old) (q.name i w) =
        (r.peer w.1.seat w.2).map (q.remote i w.1) :=
      congrArg (fun t => ((A.decode t).peer w.1.seat w.2).map (q.remote i w.1)) hv.symm
    simp only [Option.map_some, hd, hp]
    refine Prod.ext ?_ ?_
    · rfl
    change (r.peer w.1.seat w.2).bind _ = ((r.peer w.1.seat w.2).map _).bind _
    cases r.peer w.1.seat w.2 with
    | none => rfl
    | some dst => exact congrArg Relocation.seek (funext fun t => q.detect_eq self hs i j w.1 dst v t)

include hs in
theorem rebuild_eq :
    rebuild self X = q.R.localRecord q.old q.fresh q.active (q.R.links q.old q.fresh q.M) i j := by
  unfold rebuild Relocation.localRecord
  refine Prod.ext rfl (funext fun v => Prod.ext (q.member_eq self i j (hs i) v) ?_)
  exact funext fun l => congrArg (A.point Y k) (q.contact_eq self hs i j v l)

end Query
end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Tether connections and untouched exterior pins after reattachment -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}

private theorem Encloses.bond (q : A.Encloses r G Z) (j : (Z.attach G.diagram).E) :
    q.pres.toSeating.Bond (.inl (.inr j)) (.inr (.inr j)) :=
  ⟨q.pres.internal j, (q.pres.internal j).symm q.pres.proper, q.directed _, q.directed _⟩

private theorem Encloses.tether_bond (q : A.Encloses r G Z) (i : slots x ⊕ slots y) :
    q.pres.toSeating.Bond (Z.coreEnd G.diagram (boundaryEnd G.diagram i)) (Z.outerEnd G.diagram (Border.other i)) := by
  cases i with
  | inl i => exact q.bond (.inr (.inl i))
  | inr i => exact (q.bond (.inr (.inr i))).swap

namespace Relocation.Moves
variable (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "U" => A.transport Y k
local notation "W" => scheme U
local notation "edges" => R.links r s M
local notation "out" => rows U (R.write r s live edges)
local notation "seated" => h.seating ok edges
local notation "new" => Scheme.Seating.ends seated
local notation "old" => q.pres.toSeating.ends

private theorem transfer {j l : (Z.attach H.diagram).End} {w t : (Z.attach G.diagram).End}
    (bond : q.pres.toSeating.Bond w t)
    (hj : ∀ z, R.previous r M z = some (old w).1 ↔ z = (new j).1)
    (hl : ∀ z, R.previous r M z = some (old t).1 ↔ z = (new l).1)
    (ej : (new j).2.val = (old w).2.val) (el : (new l).2.val = (old t).2.val)
    (dj : w.isRight = j.isRight) (dl : t.isRight = l.isRight)
    (hop : Hops s (new j).1 (new l).1 ∧ Hops s (new l).1 (new j).1) : (seated).Bond j l := by
  have a := R.linked r s M ((hj _).mpr rfl) bond.1.1 hl hop.1
  have b := R.linked r s M ((hl _).mpr rfl) bond.2.1.1 hj hop.2
  have offset := ej.trans (bond.1.2.trans el.symm)
  exact ⟨⟨(peer_pin _).trans a.2, offset⟩, ⟨(peer_pin _).trans b.2, offset.symm⟩,
    (R.direction_at _ _ _ _ _).trans (a.1.trans (bond.2.2.1.trans dj)),
    (R.direction_at _ _ _ _ _).trans (b.1.trans (bond.2.2.2.trans dl))⟩

include move in
theorem tether_bond (full : Y.full = true) (i : slots x ⊕ slots y) :
    (seated).Bond (Z.coreEnd H.diagram (boundaryEnd H.diagram i)) (Z.outerEnd H.diagram (Border.other i)) := by
  apply h.transfer ok (q.tether_bond i) (h.old_inner ok move i) (h.old_outer ok move (Border.other i)) _
    (h.outer_end ok edges _).2 (by cases i <;> rfl) (by cases i <;> rfl) (h.tether_hops ok full i)
  rw [(h.core_end ok edges _).2, (q.core_end _).2]
  have eq := (move.mapped i).2.2
  cases i <;> exact eq

include move in
theorem outer_free (i : Border.Ends a b x y)
    (hi : A.scheme.peer (A.rows r) (old (Z.outerEnd G.diagram i)).1 = none) :
    (seated).Free (Z.outerEnd H.diagram i) := by
  have he := R.detached r s M ((h.old_outer ok move i _).mpr rfl) hi
  constructor
  · rw [peer_pin, he]
    rfl
  · rw [R.direction_at, he, q.directed]
    rcases i with (i|i)|(i|i) <;> rfl

end Relocation.Moves
end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Reattaching the unchanged border after moving the core -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment.Relocation.Moves
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation) (full : Y.full = true)

local notation "links" => R.links r s M

include move full in
theorem connected : (h.seating ok links).Connected where
  used j he := by
    rw [R.peer_at] at he
    by_contra! hn
    exact he (ite_eq_right (not_lt.mpr hn))
  bond
    | .inl e => h.core_bond ok move e
    | .inr (.inl i) => h.tether_bond ok move full (.inl i)
    | .inr (.inr i) => (h.tether_bond ok move full (.inr i)).swap
  input i := h.outer_free ok move (.inl (.inl i)) (q.pres.input i)
  output i := h.outer_free ok move (.inr (.inl i)) (q.pres.output i)

/-- The emitted attachment presents exactly the new core and the old
border, with the same exterior bit order and the same parked charges. -/
def enclose : (A.transport Y k).Encloses (R.write r s live links) H Z where
  full := full
  tether := q.tether
  core := p
  pres := (h.connected ok move full).presentation
  directed := (h.connected ok move full).directed
  occupied j := by rw [R.live_at]; exact h.in_range ok j
  slot := slot
  positive := h.positive
  internal _ := rfl
  frozen _ := rfl
  charge := h.charge links
  ordered := h.core_pin ok links

theorem exterior_pin (i : slots a ⊕ slots b) :
    let j := ((h.enclose ok move full).pres.boundary i).val
    let z := (q.pres.boundary i).val
    R.kept r j.1.1 = some z.1.1 ∧ j.1.2 = A.outer Y z.1.2 ∧ j.2.val = z.2.val := by
  have aux (i : Border.Ends a b x y) :
      let j := (h.seating ok links).ends (Z.outerEnd H.diagram i)
      let z := q.pres.toSeating.ends (Z.outerEnd G.diagram i)
      R.kept r j.1.1 = some z.1.1 ∧ j.1.2 = A.outer Y z.1.2 ∧ j.2.val = z.2.val := by
    have ht := h.outer_end ok links i
    refine ⟨?_, congrArg Prod.snd ht.1, ht.2⟩
    rw [ht.1, q.outer_end, h.kept_at]
  cases i with
  | inl i => exact aux (.inl (.inl i))
  | inr i => exact aux (.inr (.inl i))

end Unification.OmegaNetworks.Assembly.Attachment.Relocation.Moves
end

/-!
# Preserving the height of the exterior bit bank

Each exterior bit belongs to a frozen member. All the bits stored
at a new host came from its one parent, so the old height suffices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment.Relocation
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation) (full : Y.full = true)

omit [Field F] in
theorem parent_of_kept (j : Place Y k) (w : A.scheme.Vtx) (hw : R.kept r j = some w) :
    R.parent j.1 = w.1 := by
  have hh := (Option.filter_eq_some_iff.mp hw).1
  obtain ⟨t, _, ht⟩ := Option.map_eq_some_iff.mp hh
  exact congrArg Prod.fst ht

namespace Moves
local notation "U" => A.transport Y k
local notation "r'" => R.write r s live (R.links r s M)

include h ok move full in
theorem volume_le (i : B Y.scheme.m) :
    (U).scheme.load ((U).rows r') i ≤ A.scheme.load (A.rows r) (R.parent i) := by
  let p' := (h.enclose ok move full).pres
  let e := p'.boundary.symm.trans q.pres.boundary
  have he (j : (U).scheme.exposed ((U).rows r')) :
      R.parent ((U).scheme.owner _ j) = A.scheme.owner _ (e j) := by
    obtain ⟨x, rfl⟩ := p'.boundary.surjective j
    rw [show e (p'.boundary x) = q.pres.boundary x from congrArg q.pres.boundary (p'.boundary.symm_apply_apply x)]
    exact parent_of_kept _ _ (h.exterior_pin ok move full x).1
  let f (j : (U).scheme.fiber ((U).rows r') i) : A.scheme.fiber (A.rows r) (R.parent i) :=
    ⟨e j.val, (he j.val).symm.trans (congrArg R.parent j.property)⟩
  exact Fintype.card_le_of_injective f (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))

include h ok move full in
theorem fits {V height : ℕ} (fit : A.scheme.Fits (A.rows r) V height) :
    (U).scheme.Fits ((U).rows r') (volume a b Y.scheme.m) height :=
  (h.enclose ok move full).pres.fits le_rfl (fun i => (h.volume_le ok move full i).trans (fit.2 _))

end Moves
end Unification.OmegaNetworks.Assembly.Attachment.Relocation
end

/-! # Relaxing the degree and resource allowances after a contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction

open Assembly
variable {F k : Type} [Field F] [Field k] {x y : Wire} {T Y : Template F}
  {A : Attachment T} {A' : Attachment Y} {L : BorderLimit F x y}
  {r b u v z payload d B n e K K' H H' Δ Δ' Δ'' C C' : ℕ}
  {ρ c ρ' c' σ : ℝ} {P P' : Bound} {p : Prices F}

theorem relax_frame {X : Snapshot.{1} F x y} {G : Set (Table F)}
    (f : Transforms F H G X (frame A L u z payload Δ C P) n)
    (hd : Δ ≤ Δ') (hc : C ≤ C') (hb : P.load ≤ P'.load)
    (hw : P.width ≤ P'.width) (hm : P.mass ≤ P'.mass) :
    Transforms F H G X (frame A L u z payload Δ' C' P') n := by
  obtain ⟨q, hq, he⟩ := f
  refine ⟨q, hq, fun s => ?_⟩
  obtain ⟨I, _, a, l, ha, hl⟩ := he s
  have h (i : I) : Ready A L z Δ' C' P' (a i).val :=
    { (a i).property.1 with
      simple := fun h => (a i).property.1.simple (hd.trans h)
      bounded := (a i).property.1.bounded.mono hd hc hb
      width := (a i).property.1.width.trans hw
      mass := (a i).property.1.mass.trans hm }
  exact ⟨I, inferInstance, fun i => ⟨(a i).val, h i, (a i).property.2⟩, l, ha, hl⟩

omit [Field F] in
theorem Growth.overhead (g : Growth A A' r z payload n K H) (hk : K ≤ K') :
    Growth A A' r z payload n K' H :=
  { g with upper := g.upper.trans (Nat.add_le_add_left hk _)
           stations := g.stations.trans (Nat.add_le_add_left hk _) }

theorem Phase.block (q : Phase k Δ Δ' b e K ρ c) (hu : 0 < b) (hk : 0 < K)
    (hd : ∀ C, Δ ≤ C → Δ' ≤ C ^ e) (hf : 0 ≤ ρ) (hl : 0 ≤ c) :
    Block k Δ Δ' b 1 e K ρ c := by
  refine ⟨hu, by decide, hk, hd, hf, hl, fun C d B hC => ?_⟩
  obtain ⟨H, hH, run⟩ := q C d B hC
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  obtain ⟨s⟩ := run F A L P p r u v z payload σ h.toInput
  have g : Growth A s.pack r z payload 1 K H :=
    ⟨by simpa only [one_mul] using s.height, s.lower, by simpa only [one_mul] using s.upper,
      s.degree, s.full, s.single, s.spans, by simpa only [one_mul] using s.stations, s.outer, s.counters, s.labels⟩
  refine ⟨⟨s.next, s.pack, g, s.keys, s.few, relax_frame s.transfer le_rfl le_rfl le_rfl le_rfl ?_⟩⟩
  have hx := h.width
  have hs := add_nonneg h.total h.nonneg
  change P.mass + 2 * P.width ≤ P.mass + 2 * K * (P.width + (L.total + σ))
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hk
  nlinarith only [mul_nonneg (sub_nonneg.mpr hK) hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hs]

theorem Start.shrink (h : Start A L P p r b u v z payload d B n K H σ) (hk : K' ≤ K)
    (hh : 0 < H') (hH : H' ≤ H) : Start A L P p r b u v z payload d B n K' H' σ := by
  have hw := h.width
  have hZ := add_nonneg h.total h.nonneg
  have hB := (Nat.cast_nonneg u).trans h.load
  have hs : 0 < short A r z payload := by unfold short base; positivity
  refine { h with
    room := hk.trans h.room
    positive := hh
    small := (Nat.pow_le_pow_right hs hH).trans h.small
    space := (by have := h.space; omega)
    slack := le_trans ?_ h.slack
    reserve := le_trans ?_ h.reserve } <;> gcongr

theorem Block.relax (q : Block k Δ Δ' b n e K ρ c) (hk : K ≤ K') (hρ : ρ ≤ ρ') (hc : c ≤ c') :
    Block k Δ Δ' b n e K' ρ' c' := by
  refine ⟨q.unit, q.steps, q.overhead.trans_le hk, q.degree, q.factor.trans hρ, q.loss.trans hc, fun C d B hC => ?_⟩
  obtain ⟨H, hH, run⟩ := q.run C d B hC
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  obtain ⟨s⟩ := run F A L P p r u v z payload σ (h.shrink hk hH le_rfl)
  have hw := h.width
  have hZ := add_nonneg h.total h.nonneg
  have hb := (Nat.cast_nonneg u).trans h.load
  refine ⟨⟨s.next, s.pack, s.growth.overhead hk, s.keys, s.few,
    relax_frame s.transfer le_rfl le_rfl ?_ ?_ ?_⟩⟩ <;> dsimp only [limit, after] <;> gcongr

theorem Block.degree_mono (q : Block k Δ Δ' b n e K ρ c) (hd : Δ' ≤ Δ'')
    (hf : ∀ C, Δ ≤ C → Δ'' ≤ C ^ e) : Block k Δ Δ'' b n e K ρ c := by
  refine ⟨q.unit, q.steps, q.overhead, hf, q.factor, q.loss, fun C d B hC => ?_⟩
  obtain ⟨H, hH, run⟩ := q.run C d B hC
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  obtain ⟨s⟩ := run F A L P p r u v z payload σ h
  exact ⟨⟨s.next, s.pack, s.growth, s.keys, s.few, relax_frame s.transfer hd le_rfl le_rfl le_rfl le_rfl⟩⟩

end Unification.OmegaNetworks.Rounds.Contraction
end

/-! # Physical costs of two consecutive blocks -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction.Block

open Assembly
variable {F : Type} {x y : Wire} {T Y : Template F}
  {A : Attachment T} {A' : Attachment Y} {L : BorderLimit F x y}
  {r z payload n K J H : ℕ} {ρ c τ b σ : ℝ} {P : Bound}

/-- The host address can grow by `K` extra bits. Only the charge
for the *first* block is exponentiated. -/
def fee (K : ℕ) (ρ c : ℝ) := K + K * 2 ^ K + ⌈ρ + c + 1⌉₊ + 1

theorem add_fee (hj : 0 < J) : K + J ≤ fee K ρ c * J := calc
  _ ≤ K * J + J := Nat.add_le_add_right (Nat.le_mul_of_pos_right K hj) J
  _ = (K + 1) * J := by ring
  _ ≤ _ := Nat.mul_le_mul_right _ (by unfold fee; omega)

private theorem load_fee : J * K ≤ fee K ρ c * J := by
  rw [mul_comm J]
  exact Nat.mul_le_mul_right _ (by unfold fee; omega)

theorem chain_load (hl : 0 ≤ P.load) :
    (limit L (limit L P K ρ c σ) J τ b σ).load ≤
      (limit L P (fee K ρ c * J) (τ * ρ) (τ * c + b) σ).load := by
  dsimp only [limit, after]
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr load_fee) hl

theorem chain_width :
    (limit L (limit L P K ρ c σ) J τ b σ).width =
      (limit L P (fee K ρ c * J) (τ * ρ) (τ * c + b) σ).width := by
  dsimp only [limit, after]
  ring

theorem chain_mass (hj : 0 < J) (hw : 0 ≤ P.width) (ht : 0 ≤ L.total + σ) (hr : 0 ≤ ρ) (hc : 0 ≤ c) :
    (limit L (limit L P K ρ c σ) J τ b σ).mass ≤
      (limit L P (fee K ρ c * J) (τ * ρ) (τ * c + b) σ).mass := by
  let a := ⌈ρ + c + 1⌉₊
  have hs : ρ * P.width + c * (L.total + σ) + (L.total + σ) ≤ a * (P.width + (L.total + σ)) := calc
    _ ≤ (ρ + c + 1) * (P.width + (L.total + σ)) := by nlinarith only [mul_nonneg hr ht, mul_nonneg hc hw, hw]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (add_nonneg hw ht)
  have hf : K + J * a ≤ fee K ρ c * J := calc
    _ ≤ K * J + J * a := Nat.add_le_add_right (Nat.le_mul_of_pos_right K hj) _
    _ = (K + a) * J := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold fee a; omega)
  dsimp only [limit, after]
  calc
    _ ≤ (P.mass + 2 * K * (P.width + (L.total + σ))) + 2 * J * ((a : ℝ) * (P.width + (L.total + σ))) := by gcongr
    _ = P.mass + 2 * (K + J * a : ℕ) * (P.width + (L.total + σ)) := by push_cast; ring
    _ ≤ _ := by gcongr

theorem chain_seats (g : Growth A A' r z payload n K H) (hl : 0 ≤ P.load) :
    (J : ℝ) * (limit L P K ρ c σ).load * (2 ^ (Y.scheme.m + Y.scheme.h) : ℕ) ≤
      (fee K ρ c * J : ℕ) * P.load * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) := by
  have h : 2 ^ (Y.scheme.m + Y.scheme.h) ≤ (2 ^ K : ℕ) * 2 ^ (T.scheme.m + T.scheme.h) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := g.upper; have := g.height; omega)
  have hf : K * 2 ^ K * J ≤ fee K ρ c * J := Nat.mul_le_mul_right _ (by unfold fee; omega)
  change (J : ℝ) * (K * P.load) * _ ≤ _
  calc
    _ ≤ (J : ℝ) * (K * P.load) * (2 ^ K * 2 ^ (T.scheme.m + T.scheme.h) : ℕ) := by gcongr
    _ = (K * 2 ^ K * J : ℕ) * P.load * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) := by push_cast; ring
    _ ≤ _ := by gcongr

end Unification.OmegaNetworks.Rounds.Contraction.Block
end

/-! # Reserving wire histories within the frozen-charge bound -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds
open Packing

namespace Contraction

private def allowance (s : Plan) := 2 * s.K * (s.A * (1 + s.d) ^ 2 + s.A + 1)

def reserve (s : Plan) (L : ℝ) : ℕ := ⌈(allowance s : ℝ) * L⌉₊

/-- One extra unit in the coefficient covers rounding the cap when `1 ≤ L`. -/
def discount (s : Plan) := Nat.clog 2 ((allowance s + 1) * s.D)

variable {s : Plan} {L : ℝ}

theorem le_reserve (hs : s.Fits) (hL : 1 ≤ L) :
    2 * s.K * (s.A * (1 + (s.d : ℝ)) ^ 2 * L + (s.A / Real.sqrt s.D * L + L / s.D)) ≤ reserve s L := by
  have hd : (1 : ℝ) ≤ s.D := Nat.one_le_cast.mpr (le_trans (by decide) (s.two hs))
  calc
    _ ≤ 2 * s.K * (s.A * (1 + (s.d : ℝ)) ^ 2 * L + (s.A * L + L)) := by
      gcongr
      · exact div_le_self (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr hd)
      · exact div_le_self (by linarith) hd
    _ = (allowance s : ℝ) * L := by unfold allowance; push_cast; ring
    _ ≤ _ := Nat.le_ceil _

theorem discount_bound (hs : s.Fits) (hL : 1 ≤ L) :
    s.C * (10000 * L) / Real.sqrt s.D + (reserve s L : ℝ) / (2 : ℝ) ^ (discount s) ≤
      s.A / Real.sqrt s.D * L := by
  have hd : (1 : ℝ) ≤ s.D := Nat.one_le_cast.mpr (le_trans (by decide) (s.two hs))
  have hcap : (reserve s L : ℝ) ≤ (allowance s + 1) * L := calc
    _ ≤ (allowance s : ℝ) * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by linarith
  have hsize : ((allowance s : ℝ) + 1) * s.D ≤ (2 : ℝ) ^ (discount s) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ((allowance s + 1) * s.D)
  have small : (reserve s L : ℝ) / (2 : ℝ) ^ (discount s) ≤ L / Real.sqrt s.D := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ ((allowance s : ℝ) + 1) * L * s.D :=
        mul_le_mul hcap (Real.sqrt_le_self_iff.mpr (.inr hd)) (by positivity) (by positivity)
      _ = L * (((allowance s : ℝ) + 1) * s.D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize (by positivity)
  calc
    _ ≤ s.C * (10000 * L) / Real.sqrt s.D + L / Real.sqrt s.D := add_le_add_right small _
    _ = ((s.C : ℝ) * 10000 + 1) / Real.sqrt s.D * L := by ring
    _ ≤ _ := by gcongr; simp [Plan.A]; linarith

end Contraction

open scoped Classical

theorem Concentrated.reserve {F : Type} {x y : Wire} {h u : ℕ}
    {Q : LocalTerm F x y h u} {s : Plan} (hs : s.Fits) {L : ℝ} {T R g : ℕ}
    {P : Input F x y h s.D T R g (10000 * L)} (hq : Concentrated P Q s.C s.d 10)
    (hL : 1 ≤ L) (hT : 0 < T) (hu : 0 < u) :
    Fringe.Z { Q.fringe (s.two hs) with
      cap := Contraction.reserve s L, discount := Contraction.discount s } ≤ s.A / Real.sqrt s.D * L ∧
      ((Q.host (s.two hs) hu).X : ℝ) ≤ s.A * (1 + (s.d : ℝ)) ^ 2 * L := by
  refine ⟨?_, (hq.raw hs (by positivity) hT hu).2⟩
  refine le_trans ?_ (Contraction.discount_bound hs hL)
  apply add_le_add _ le_rfl
  exact (le_add_of_nonneg_right (Fringe.reserve_nonneg _)).trans (hq.frozen_mass (s.two hs) hT)

end Unification.OmegaNetworks.Rounds
end

/-! # From a concentrated term to a restorable attached core -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction
open Assembly Packing Finset

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
    (A : Attachment D) (s : Plan) (T : ℕ) (L : ℝ) (z payload : ℕ)

structure Protected {I : Type} [Fintype I] {a b : Wire}
    (G : Fringe a b I) (Z : Border F I x y a b) : Prop where
  cover : ∀ i, (wd (Z.table i).1 + wd (Z.table i).2.1 : ℕ) ≤ G.charge i
  square : (∑ i, G.charge i ^ 2) ≤ (s.A : ℝ) * L * T
  maximum : ∀ i, G.charge i ≤ (s.A : ℝ) * s.D * T
  fixed : ∀ i, G.charge i ≤ (s.C : ℝ) * s.D * T

abbrev fringe : BorderLimit F x y where
  denom := s.D ^ 4
  discount := discount s
  cap := reserve s L
  total := s.A / Real.sqrt s.D * L
  test _ _ _ _ G Z := Protected s T L G Z

abbrev origin : Bound := ⟨T / s.D, s.A * (1 + (s.d : ℝ)) ^ 2 * L, 0⟩

abbrev destination : Bound :=
  ⟨T, (s.ρ * s.A * (1 + (s.d : ℝ)) ^ 2 + s.loss * ((s.A + 1) / Real.sqrt s.D)) * L, reserve s L⟩

abbrev initial := frame (x := x) (y := y) A (fringe s T L) (s.b * z) z payload s.c (s.D ^ s.c) (origin s T L)
abbrev final := frame (x := x) (y := y) A (fringe s T L) z z payload 3 s.full (destination s T L)

variable {A s T L z payload}

theorem allocation (hs : s.Fits) (hz : 0 < z) (hunit : T ≤ z * s.M)
    (X : (final (x := x) (y := y) A s T L z payload).state) :
    Nonempty (X.val.G.Restore s.full s.slots s.slots) := by
  have h := X.property.1
  have hd : (1 : ℝ) ≤ s.D := by exact_mod_cast (show 1 ≤ s.D by have := s.two hs; omega)
  have hcap := s.slots_cover hs T z hunit
  have lower (i : X.val.T) : (z : ℝ) ≤ X.val.L.charge i := by
    obtain ⟨n, hn, he⟩ := h.charge i
    rw [he]
    exact Nat.cast_le.mpr hn
  have upper (i : X.val.T) : X.val.L.charge i ≤ (s.slots : ℝ) * z := calc
    _ ≤ (s.C : ℝ) * s.D * T := h.test.fixed i
    _ ≤ (s.D : ℝ) ^ 2 * T := by
      rw [pow_two]
      gcongr
      exact s.small.trans hs.degree
    _ ≤ (s.D : ℝ) ^ 4 * T := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by decide)) (Nat.cast_nonneg _)
    _ ≤ _ := hcap
  have ha : (T : ℝ) ≤ X.val.L.scale * (s.slots * (z : ℝ)) := by
    rw [h.scale, show (fringe (F := F) (x := x) (y := y) s T L).denom = s.D ^ 4 from rfl,
      Nat.cast_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm (T : ℝ)]
    exact hcap
  exact X.val.G.restore s.full s.slots s.slots T z (Nat.cast_pos.mpr hz) h.bounded ha
    (fun i => ⟨lower i, upper i⟩) (fun i => Nat.cast_le.mpr (h.parallel i))

end Unification.OmegaNetworks.Rounds.Contraction
end

/-!
# Concentration bounds for a specified ordering of the core packets

The presentation fixes a packet order. Changing this order leaves the
initial charge, core width and parallel tether counts unchanged.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction
open Assembly Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h u : ℕ} {s : Plan} (hs : s.Fits)
    (L : ℝ) (Q : LocalTerm F x y h u)

abbrev frozen : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed :=
  { Q.fringe (s.two hs) with cap := reserve s L, discount := discount s }

variable (hu : 0 < u) (E : Packets Q.freeze.core u)

abbrev hosted := Q.frame.hostOf hu (frozen hs L Q) rfl E

local notation "G" => hosted hs L Q hu E
local notation "old" => Q.host (s.two hs) hu

theorem hosted_load (v : Q.V) (i : Cell h) : (G).load v i = (old).load v i := by
  have hae := HostNet.load_eq (G) (v, i)
  have hbe := HostNet.load_eq (old) (v, i)
  rw [show (G).past (v, i) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero] at hae
  rw [show (old).past (v, i) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero] at hbe
  exact hae.trans hbe.symm

theorem hosted_width : (G).X = (old).X := by
  have he := Fintype.card_congr ((G).units.bits.symm.trans (old).units.bits)
  simpa only [HostNet.X, Fintype.card_prod, Fintype.card_fin] using he

variable {L Q} {R T g : ℕ} {P : Rounds.Input F x y h s.D T R g (10000 * L)}
    (hc : Concentrated P Q s.C s.d 10)

include hc in
theorem protected_charge (hL : 0 ≤ L) : Protected s T L (frozen hs L Q) Q.freeze.border where
  cover i := Q.cover i.val
  square := hc.frozenSquare.trans (mul_le_mul_of_nonneg_right (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right s.cost_le hL) (Nat.cast_nonneg T))
  maximum i := by
    refine (hc.frozenMax i).trans ?_
    gcongr
    unfold Plan.A
    omega
  fixed := hc.frozenMax

include hc in
theorem hosted_bounded : (G).Bounded s.c (s.D ^ s.c) (origin s T L).load := by
  have hd := s.two hs
  have t := (hc.bounded hd hu (s.small.trans hs.degree)).mono s.small
    (Nat.pow_le_pow_right (by omega) s.small) le_rfl
  exact ⟨t.1, t.2.1, fun v i => (hosted_load hs L Q hu E v i).le.trans (t.2.2 v i)⟩

end Unification.OmegaNetworks.Rounds.Contraction
end

/-! # Admitting a posted term of the concentration expansion -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
    {A : Attachment D} {s : Plan} {z : ℕ} (hs : s.Fits) (L : ℝ)
    (Q : LocalTerm F x y D.scheme.h (s.b * z)) (hu : 0 < s.b * z) (E : Packets Q.freeze.core (s.b * z))
    {rows : A.format.obj} (q : A.Encloses rows (hosted hs L Q hu E) Q.freeze.border)

abbrev incoming : Attachment.Data A x y (s.b * z) where
  T := Q.freeze.Fixed
  a := Q.freeze.x
  b := Q.freeze.y
  L := frozen hs L Q
  G := hosted hs L Q hu E
  Z := Q.freeze.border
  raw := rows
  q := q

variable {L Q hu E} {T R g : ℕ} {P : Rounds.Input F x y D.scheme.h s.D T R g (10000 * L)}
local notation "X" => incoming hs L Q hu E q

theorem incoming_ready (hc : Concentrated P Q s.C s.d 10) (hL : 1 ≤ L) (hT : 0 < T)
    (hv : Nonempty Q.V) (hn : (X).Neutral)
    (hspan : ∀ j, s.b * z ≤ q.core.post.toPresentation.borderWidth j)
    (hi : ∀ i : Q.freeze.Fixed, ∃ n : ℕ, Q.charge i.val = n) :
    Ready A (fringe s T L) z s.c (s.D ^ s.c) (origin s T L) X := by
  have hz : z ≤ s.b * z := Nat.le_mul_of_pos_left z (Nat.pos_of_mul_pos_right hu)
  have hr := hc.reserve hs hL hT hu
  refine ⟨hn, hv, (by intro h; unfold Plan.c at h; omega), hspan, ?_, ?_, rfl, rfl, hr.1, ?_,
    protected_charge hs hc (by positivity), hosted_bounded hs hu E hc, ?_, ?_⟩
  · intro i
    exact hz.trans (Q.parallel (s.two hs) hu i)
  · change 1 / (s.D : ℝ) ^ 4 = 1 / (s.D ^ 4 : ℕ)
    rw [Nat.cast_pow]
  · intro i
    obtain ⟨n, he⟩ := hi i
    refine ⟨n, hz.trans ?_, he⟩
    exact Nat.cast_le.mp ((Q.floor i.val).trans_eq he)
  · change ((hosted hs L Q hu E).X : ℝ) ≤ _
    rw [hosted_width]
    exact hr.2
  · change (↑(∑ _ : Q.V × Cell D.scheme.h, (0 : ℕ)) : ℝ) ≤ 0
    rw [Finset.sum_const_zero, Nat.cast_zero]

end Unification.OmegaNetworks.Rounds.Contraction
end

/-! # Running the core contractions at the scale of a complete round -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction
open Assembly

variable {F k : Type} [Field F] [Field k] {x y : Wire} {D : Template F}

/-- The output carries the same exterior records and frozen-charge bounds. -/
structure Result (A : Attachment D) (s : Plan) (T : ℕ) (L : ℝ) (z payload : ℕ)
    (p : Prices F) (r H : ℕ) where
  next : Template F
  pack : Attachment next
  growth : Growth A pack r z payload s.n s.K H
  keys : Finset (Table F)
  few : keys.card ≤ (short A r z payload) ^ H
  transfer : Transforms F ((short A r z payload) ^ H) keys (initial (x := x) (y := y) A s T L z payload)
    (final pack s T L z payload) (size (x := x) (y := y) A p r z payload H)

private def ceiling (s : Plan) := s.M + s.D ^ 4 + 2 ^ discount s

theorem reduce {s : Plan} (hs : s.Fits)
    (q : Block k s.c 3 s.b s.n s.e s.K s.ρ s.loss) (d : ℕ) :
    ∃ H, 0 < H ∧ ∀ (F : Type) [Field F] [Fintype F] [Algebra k F]
      {x y : Wire} {D : Template F} (A : Attachment D) (T : ℕ) (L : ℝ)
      (z payload : ℕ) (p : Prices F) (r : ℕ),
      1 ≤ L → 0 < z → (s.b * z) * s.D ^ s.c ≤ T → T ≤ z * s.M → s.n * r ≤ D.scheme.h → s.K ≤ 2 ^ r →
      (s.K : ℝ) * T * (2 ^ (D.scheme.m + D.scheme.h) : ℕ) ≤ L * (2 : ℝ) ^ r →
      D.scheme.d ≤ d → D.full = true → D.scheme.k = 0 →
      Nat.clog 2 (Nat.card F) ≤ 2 ^ r → 4 * D.scheme.h ≤ D.scheme.m →
      (short A r z payload) ^ H ≤ D.scheme.m → 2 * (D.scheme.m + s.n * r + s.K) ≤ p.w →
      Nonempty (Result (x := x) (y := y) A s T L z payload p r H) := by
  have hd : (1 : ℝ) ≤ s.D := by exact_mod_cast (show 1 ≤ s.D by have := s.two hs; omega)
  have hd₀ : (0 : ℝ) < s.D := zero_lt_one.trans_le hd
  have hdeg := Nat.le_self_pow (show s.c ≠ 0 by unfold Plan.c; omega) s.D
  obtain ⟨H, hH, run⟩ := q.run (s.D ^ s.c) d (ceiling s) (hs.degree.trans hdeg)
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y D A T L z payload p r hL hz hunit hunit' hlen hroom slack hc hf hk hal hfour hsmall hspace
  let X : BorderLimit F x y := fringe s T L
  let P := origin s T L
  have hu : (s.b * z : ℕ) ≤ P.load := (le_div_iff₀ hd₀).mpr (by
    exact_mod_cast (Nat.mul_le_mul_left (s.b * z) hdeg).trans hunit)
  have hmax : P.load ≤ ceiling s * (z : ℝ) := calc
    _ ≤ (T : ℝ) := div_le_self (by positivity) hd
    _ ≤ (z : ℝ) * s.M := by exact_mod_cast hunit'
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (by unfold ceiling; have := Nat.zero_le (2 ^ discount s); omega)) (by positivity)
  have ht : 0 ≤ X.total := by unfold X fringe; positivity
  have hw : 0 ≤ P.width := by unfold P origin; positivity
  have hσ : 0 ≤ L / s.D := by positivity
  have hK : (1 : ℝ) ≤ s.K := by exact_mod_cast q.overhead
  have hres : P.mass + 2 * s.K * (P.width + (X.total + L / s.D)) ≤ X.cap := by
    simpa only [P, origin, zero_add, X, fringe] using le_reserve hs hL
  have hhist : P.mass + 2 * P.width ≤ X.cap := by
    refine le_trans ?_ hres
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) hw,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) s.K) (add_nonneg ht hσ)]
  have hsl : (s.K : ℝ) * P.load * (2 ^ (D.scheme.m + D.scheme.h) : ℕ) ≤ L / s.D * (2 : ℝ) ^ r := by
    change (s.K : ℝ) * (T / (s.D : ℝ)) * _ ≤ _
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right slack hd₀.le
  have pre : Start A X P p r s.b (s.b * z) z z payload d (ceiling s) s.n s.K H (L / s.D) :=
    ⟨⟨rfl, hz, le_rfl, hu, hmax, (by change 0 < s.D ^ 4; have := s.two hs; positivity),
      (Nat.le_add_left ..).trans (Nat.le_add_right ..), Nat.le_add_left .., ht,
      (Nat.le_mul_of_pos_left _ q.steps).trans hlen, hroom, hc, hf, hk, hH, hal, hfour,
      hsmall, (by omega), hw, le_rfl, hhist, hsl⟩, hσ, hlen, hspace, hres⟩
  obtain ⟨v⟩ := run F A X P p r (s.b * z) z z payload _ pre
  refine ⟨⟨v.next, v.pack, v.growth, v.keys, v.few, relax_frame v.transfer le_rfl (pow_mul ..).ge ?_ ?_ hres⟩⟩
  · change (s.K : ℝ) * (T / (s.D : ℝ)) ≤ T
    rw [← mul_div_assoc, div_le_iff₀ hd₀, mul_comm (T : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.overhead) (by positivity)
  · have hh : L / (s.D : ℝ) ≤ L / Real.sqrt s.D :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_self_iff.mpr (.inr hd))
    calc
      _ ≤ s.ρ * P.width + s.loss * (X.total + L / Real.sqrt s.D) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) q.loss)
      _ = _ := by dsimp only [P, origin, X, fringe, destination]; ring

end Unification.OmegaNetworks.Rounds.Contraction
end

/-!
# The cost of a transfer using wide tagged permutation

Pad the control width past the sorting threshold. The bound on
the number of contacts pays for the dyadic payload transfer as well.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction.Prices
open Assembly Coloring

variable {F : Type} [Field F] (W : Prices F)

def transferCost (m V k m' V' k' p : ℕ) :=
  let q := max k k'
  500000 * ((102 + q) ^ 8 + W.W) * (q + 1) ^ 2 * (1 + (V + V') + 2 ^ p * (2 ^ m + 2 ^ m') * (W.w ^ W.power + W.w + 1))

def shipment (size m V k m' V' k' p l n : ℕ) :=
  let v := (Payload.Script.item l p n).width + W.w ^ W.power
  4 * size + (Payload.Script.cost m k m' k' p l v (W.W * (2 ^ m * v)) (W.W * (2 ^ m' * v)) +
    Payload.Script.commandCost m V k m' V' k' (2 ^ p) p l n) +
    W.transferCost m V k m' V' k' p

variable {I : Type*} {X Y : Format} {x : I → X.obj} {y : I → Y.obj} {weight : I → F}
  {u s : ℕ} {L : Set (Table F)} {m V k m' V' k' p l n : ℕ}
local notation "Ch" => PeerLayout.S m V k m' V' k' (2 ^ p)
local notation "Cmd" => Payload.Script m m' p l n

private theorem kernel (hu : 3 ≤ u) (ht : 2 ^ p * ((max k k' + 1) * (2 ^ m + 2 ^ m')) < 2 ^ W.w) :
    Kernel F u L ((Ch).control.pair (Fmt.payload m V k)) (Fmt.payload m' V' k')
      ((Ch).kernel F) (W.transferCost m V k m' V' k' p) := by
  have h := payload_kernel (K := F) (L := L) m V k m' V' k' (2 ^ p) hu ht W.tag
  simp only [payloadChannels] at h
  unfold PeerLayout.S PeerLayout.P transferCost
  exact h

theorem ship {cmd : I → (Cmd).obj} {f : I → (Fmt.payload m V k).obj} {g : I → (Fmt.payload m' V' k').obj}
    (hu : 3 ≤ u) (hm : 1 ≤ m) (hm' : 1 ≤ m') (ht : 2 ^ p * ((max k k' + 1) * (2 ^ m + 2 ^ m')) < 2 ^ W.w)
    (h : Computes F u L X (.pair Y Cmd) x (fun i => (y i, cmd i)) weight s)
    (ok : ∀ i b, (Ch).Carries (Payload.Script.decode le_rfl (cmd i)) (f i) b ↔ g i = b) :
    Computes F u L (.pair X (Fmt.payload m V k)) (.pair Y (Fmt.payload m' V' k'))
      (fun i => (x i, f i)) (fun i => (y i, g i)) weight (s + W.shipment Y.width m V k m' V' k' p l n) := by
  let v := (Payload.Script.item l p n).width + W.w ^ W.power
  have width : 2 ^ m + 2 ^ m' < 2 ^ W.w :=
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ (by positivity))).trans_lt ht
  have a : m ≤ W.w := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_right _ _).trans_lt width)).le
  have b : m' ≤ W.w := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_left _ _).trans_lt width)).le
  obtain ⟨q, hq, h₁⟩ := W.tag m v hm a (Nat.le_add_left ..)
  obtain ⟨r, hr, h₂⟩ := W.tag m' v hm' b (Nat.le_add_left ..)
  have hh := h.shipped ok hu h₁ h₂ (Nat.le_add_right _ _) (W.kernel hu ht)
  refine hh.mono ?_
  have he : Payload.Script.cost m k m' k' p l v q r ≤
      Payload.Script.cost m k m' k' p l v (W.W * (2 ^ m * v)) (W.W * (2 ^ m' * v)) := by
    unfold Payload.Script.cost
    gcongr
  rw [add_assoc s]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_right he _) _) _) _

end Unification.OmegaNetworks.Rounds.Contraction.Prices
end

/-! # Compacting the frozen selectors after either elementary phase -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction
open Packing Assembly
variable {F : Type} [Field F] {T Y : Template F} {A : Attachment T} {x y : Wire}
  {L : BorderLimit F x y} {k N u z payload Δ C : ℕ} {P : Bound}

theorem Ready.shrink {s : (A.transport Y k).Data x y u}
    (h : Ready (A.transport Y k) L z Δ C P s) (hs : A.Sparse Y k N s.raw) :
    Ready (A.shrink Y k N) L z Δ C P (s.shrink hs) where
  neutral := h.neutral
  live := h.live
  simple := h.simple
  span := by
    change ∀ j, u ≤ (s.q.shrink hs).core.post.toPresentation.borderWidth j
    rw [s.q.shrink_core hs]
    exact h.span
  parallel := h.parallel
  scale := h.scale
  discount := h.discount
  cap := h.cap
  total := h.total
  charge := h.charge
  test := h.test
  bounded := h.bounded
  width := h.width
  mass := h.mass

abbrev interim (A : Attachment T) (Y : Template F) (k N : ℕ) (L : BorderLimit F x y)
    (u z payload Δ C : ℕ) (P : Bound) :=
  (A.transport Y k).frame x y u payload
    (fun s => Ready (A.transport Y k) L z Δ C P s ∧ A.Sparse Y k N s.raw)

theorem shrink {n : ℕ} {W : Set (Table F)} (hu : 3 ≤ n)
    (fit : A.shrinkWidth Y k N ≤ n) (allow : A.shrinkGate Y k N ∈ W) :
    Transforms F n W (interim A Y k N L u z payload Δ C P)
      (frame (A.shrink Y k N) L u z payload Δ C P) (A.shrinkCost Y k N x y payload) :=
  Attachment.shrink_frames hu fit allow (fun _ h => h.2) (fun _ h => h.1.shrink h.2)

end Unification.OmegaNetworks.Rounds.Contraction
end

/-! # The available reserves and address space at the intermediate boundary -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction
open Assembly Block
variable {F : Type} [Field F] {x y : Wire} {T Y : Template F}
  {A : Attachment T} {A' : Attachment Y} {L : BorderLimit F x y}
  {r b b' u v z payload d B n n' K J H G H' : ℕ}
  {ρ c σ : ℝ} {P : Bound} {p : Prices F}

variable (h : Start A L P p r (b * b') u v z payload d B (n + n') (fee K ρ c * J) G σ)

include h

theorem Start.first (hb : 0 < b') (hj : 0 < J) (hh : 0 < H) (hH : H ≤ G) :
    Start A L P p r b u (b' * v) z payload d B n K H σ := by
  have hk := (Nat.le_add_right K J).trans (add_fee (ρ := ρ) (c := c) hj)
  have f := h.shrink hk hh hH
  have hn := Nat.mul_le_mul_right r (Nat.le_add_right n n')
  exact { f with
    units := by rw [h.units, mul_assoc]
    vpos := h.vpos.trans (Nat.le_mul_of_pos_left _ hb)
    height := hn.trans f.height
    space := by have := f.space; omega }

theorem Start.second (hb : 0 < b) (hn : 0 < n') (hk : 0 < K) (hj : 0 < J)
    (hr : 0 ≤ ρ) (hc : 0 ≤ c) (hh : 0 < H') (g : Growth A A' r z payload n K H)
    (hs : (short A' r z payload) ^ H' ≤ (short A r z payload) ^ G) :
    Start A' L (limit L P K ρ c σ) p r b' (b' * v) v z payload H (K * B) n' J H' σ := by
  let Q := limit L P K ρ c σ
  have hfee := add_fee (K := K) (ρ := ρ) (c := c) hj
  have hw := h.width
  have ht := add_nonneg h.total h.nonneg
  have hl := (Nat.cast_nonneg u).trans h.load
  have hw' : 0 ≤ Q.width := add_nonneg (mul_nonneg hr hw) (mul_nonneg hc ht)
  have hm' : 0 ≤ Q.mass := by
    have := h.mass
    unfold Q limit
    positivity
  have hn' : n' * r ≤ Y.scheme.h := by
    have := g.height
    have ht := h.height
    rw [add_mul] at ht
    omega
  have hspace : 2 * (Y.scheme.m + n' * r + J) ≤ p.w := by
    have := g.upper
    have ht := h.space
    rw [add_mul] at ht
    omega
  have hreserve : Q.mass + 2 * J * (Q.width + (L.total + σ)) ≤ L.cap :=
    (chain_mass (τ := 0) (b := 0) hj hw ht hr hc).trans h.reserve
  have hKK : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hJJ : (1 : ℝ) ≤ J := by exact_mod_cast hj
  refine ⟨⟨rfl, h.zpos, h.vpos, ?_, ?_, h.denom, h.scale.trans (Nat.le_mul_of_pos_left _ hk),
    h.discount.trans (Nat.le_mul_of_pos_left _ hk), h.total, (Nat.le_mul_of_pos_left _ hn).trans hn',
    (Nat.le_add_left J K).trans (hfee.trans h.room), g.degree, g.full, g.single, hh, h.alphabet,
    (by have := h.four; have := g.height; have := g.lower; omega), hs.trans (h.small.trans g.lower),
    (by omega), hw', hm', ?_, (chain_seats g hl).trans h.slack⟩, h.nonneg, hn', hspace, hreserve⟩
  · have hv : b' * v ≤ u := by rw [h.units, mul_assoc]; exact Nat.le_mul_of_pos_left _ hb
    exact ((Nat.cast_le.mpr hv).trans h.load).trans (le_mul_of_one_le_left hl hKK)
  · change K * P.load ≤ (K * B : ℕ) * (z : ℝ)
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.ceiling (Nat.cast_nonneg _)
  · change Q.mass + 2 * Q.width ≤ L.cap
    refine le_trans ?_ hreserve
    nlinarith only [mul_nonneg (sub_nonneg.mpr hJJ) hw', mul_nonneg (Nat.cast_nonneg (α := ℝ) J) ht]

end Unification.OmegaNetworks.Rounds.Contraction
end

/-!
# Composing contractions with frozen vertices

Form the union of the two finite sets of labels. Since both
transformations use the same border and intermediate port order,
composition sums exactly over the intermediate records.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction
open Assembly
open scoped Classical

variable {F k : Type} [Field F] [Field k] {x y : Wire} {T : Template F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r u v w z payload Δ Δ' Δ'' C C' C'' b b' n n' e e' K J H H' : ℕ} {ρ c τ a σ : ℝ}

private theorem Stop.chain (s : Stop A L P p r u v z payload Δ Δ' C C' n K H ρ c σ)
    (t : Stop s.pack L (limit L P K ρ c σ) p r v w z payload Δ' Δ'' C' C'' n' J H' τ a σ)
    (hj : 0 < J) (hl : 0 ≤ P.load) (hw : 0 ≤ P.width) (ht : 0 ≤ L.total + σ)
    (hr : 0 ≤ ρ) (hc : 0 ≤ c) :
    Nonempty (Stop A L P p r u w z payload Δ Δ'' C C'' (n + n') (Block.fee K ρ c * J)
      (Growth.join n K H H') (τ * ρ) (τ * c + a) σ) := by
  let U := s.keys ∪ t.keys
  let h := s.growth.keys H'
  have h₁ := (Nat.le_add_right ..).trans h
  have h₂ := (Nat.le_add_left ..).trans h
  have f := s.transfer.widen (L' := ↑U) h₁ (fun _ he => Finset.mem_union_left _ he)
  have g := t.transfer.widen (L' := ↑U) h₂ (fun _ he => Finset.mem_union_right _ he)
  refine ⟨⟨t.next, t.pack, (s.growth.comp t.growth).overhead (Block.add_fee hj), U,
    (Finset.card_union_le ..).trans ((Nat.add_le_add s.few t.few).trans h), ?_⟩⟩
  exact relax_frame ((f.comp g).mono (s.growth.cost H' p)) le_rfl le_rfl
    (Block.chain_load hl) Block.chain_width.le (Block.chain_mass hj hw ht hr hc)

theorem Block.comp (s : Block k Δ Δ' b n e K ρ c) (t : Block k Δ' Δ'' b' n' e' J τ a) :
    Block k Δ Δ'' (b * b') (n + n') (e * e') (Block.fee K ρ c * J) (τ * ρ) (τ * c + a) := by
  have hp := (Nat.add_pos_left s.overhead J).trans_le (Block.add_fee (ρ := ρ) (c := c) t.overhead)
  refine ⟨Nat.mul_pos s.unit t.unit, Nat.add_pos_left s.steps _, hp, ?_, mul_nonneg t.factor s.factor,
    add_nonneg (mul_nonneg t.factor s.loss) t.loss, fun C d B hC => ?_⟩
  · intro C hC
    rw [pow_mul]
    exact t.degree _ (s.degree C hC)
  obtain ⟨H, hH, step⟩ := s.run C d B hC
  obtain ⟨H', hH', next⟩ := t.run (C ^ e) H (K * B) (s.degree C hC)
  have hs := (Nat.le_add_right H H').trans (Growth.add_le n K H H')
  refine ⟨Growth.join n K H H', hH.trans_le hs, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  obtain ⟨f⟩ := step F A L P p r u (b' * v) z payload σ (h.first t.unit t.overhead hH hs)
  have h' := h.second s.unit t.steps s.overhead t.overhead s.factor s.loss hH' f.growth
    ((Nat.le_add_left ..).trans (f.growth.keys H'))
  obtain ⟨g⟩ := next F f.pack L _ p r (b' * v) v z payload σ h'
  rw [pow_mul]
  exact f.chain g t.overhead ((Nat.cast_nonneg u).trans h.load) h.width
    (add_nonneg h.total h.nonneg) s.factor s.loss

end Unification.OmegaNetworks.Rounds.Contraction
end

/-! # Repeated contraction and degree reset on an attached core -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction
open Packing

variable {k : Type} [Field k]

private theorem subrounds (sub : SubroundRule k) (P : Gadget k) (Δ : ℕ) (hΔ : 3 ≤ Δ)
    (t : ℕ) (ht : 0 < t) :
    ∃ K c, Block k Δ (Δ ^ (degreePower ^ t)) (P.b ^ t) t (degreePower ^ t) K (P.ratio ^ t) c := by
  have step (D : ℕ) (hd : 3 ≤ D) :
      ∃ K, Block k D (D ^ degreePower) P.b 1 degreePower K P.ratio 1 := by
    obtain ⟨K, hK, p⟩ := sub P D hd
    exact ⟨K, p.block P.pos hK (fun _ h => Nat.pow_le_pow_left h _) P.ratio_bounds.1 zero_le_one⟩
  have : 0 < degreePower := by decide
  induction t, ht using Nat.le_induction with
  | base =>
    obtain ⟨K, p⟩ := step Δ hΔ
    exact ⟨K, 1, by simpa only [pow_one] using p⟩
  | succ t _ ih =>
    obtain ⟨K, c, p⟩ := ih
    obtain ⟨K', q⟩ := step (Δ ^ (degreePower ^ t)) (hΔ.trans (Nat.le_self_pow (by positivity) _))
    have h := p.comp q
    rw [← pow_mul Δ (degreePower ^ t) degreePower, ← pow_succ degreePower,
      ← pow_succ P.b, ← pow_succ' P.ratio] at h
    exact ⟨_, _, h⟩

private theorem beat (sub : SubroundRule k) (reset : ResetRule k) (tag : Radix.WideTag k)
    (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ b n e K c, 0 < e ∧ Block k Δ 3 b n e K (1 / 2) c := by
  obtain ⟨P⟩ := gadget_exists k
  obtain ⟨t, y, w, R, c, ht, hw, hc, hsize, en, hdecay⟩ :=
    choose_rotor (.inl tag) Δ degreePower P.ratio 250 P.ratio_bounds.1 P.ratio_bounds.2 (by norm_num)
  obtain ⟨K, a, p⟩ := subrounds sub P Δ hΔ t ht
  have : 0 < degreePower := by decide
  let D := Δ ^ (degreePower ^ t)
  have hd : 3 ≤ D := hΔ.trans (Nat.le_self_pow (by positivity) _)
  have enough : 4 * coreBins D ≤ 2 ^ y := by
    simpa only [coreBins, mul_assoc] using en D le_rfl
  obtain ⟨K', hK', q⟩ := reset y w D R c hw hd enough hc
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsize)
  have hp : 0 ≤ 2 * resetWidth c w := by unfold resetWidth; positivity
  have q' := q.block (by decide) hK'
    (fun C hC => (hd.trans hC).trans (Nat.le_self_pow (by positivity) C)) hp hp
  have bound : 2 * resetWidth c w ≤ 250 * (1 + c + Nat.clog 2 w) := by
    unfold resetWidth
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 w)]
  have decrease := (mul_le_mul_of_nonneg_right bound (pow_nonneg P.ratio_bounds.1 t)).trans hdecay
  exact ⟨_, _, _, _, _, by positivity, (p.comp q').relax le_rfl decrease le_rfl⟩

/-- Prepending the same block keeps its composition fee fixed. The loss
after each repetition is bounded by a geometric sum. -/
theorem Block.iterate {Δ b n e K : ℕ} {c : ℝ} (p : Block k Δ 3 b n e K (1 / 2) c)
    (hΔ : 3 ≤ Δ) (he : 0 < e) (t : ℕ) (ht : 0 < t) :
    Block k Δ 3 (b ^ t) (n * t) (e ^ t) ((fee K (1 / 2) c) ^ t) ((1 / 2) ^ t) (2 * c) := by
  let H := Block.fee K (1 / 2) c
  have w := p.degree_mono hΔ (fun D hd => hd.trans (Nat.le_self_pow he.ne' D))
  have hk : K ≤ H := by unfold H Block.fee; omega
  have hit (t : ℕ) (ht : 0 < t) :
      Block k Δ 3 (b ^ t) (n * t) (e ^ t) (H ^ t) ((1 / 2) ^ t) (2 * c * (1 - (1 / 2) ^ t)) := by
    induction t, ht using Nat.le_induction with
    | base =>
      simp only [Nat.succ_eq_add_one, Nat.zero_add, pow_one, mul_one, show 2 * c * (1 - (1 / 2)) = c by ring]
      exact p.relax hk le_rfl le_rfl
    | succ t _ ih =>
      have h := w.comp ih
      rw [show Block.fee K (1 / 2) c = H from rfl,
        ← pow_succ' b, ← pow_succ' e, ← pow_succ' H, ← pow_succ (1 / 2 : ℝ),
        show n + n * t = n * (t + 1) by ring,
        show (1 / 2 : ℝ) ^ t * c + 2 * c * (1 - (1 / 2) ^ t) = 2 * c * (1 - (1 / 2) ^ (t + 1)) by rw [pow_succ]; ring] at h
      exact h
  refine (hit t ht).relax le_rfl le_rfl ?_
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) p.loss) (sub_le_self _ (by positivity))

/-- For any positive number of repetitions the core degree returns to three
and the width factor halves at each repetition, with uniformly bounded loss. -/
theorem beats (sub : SubroundRule k) (reset : ResetRule k) (tag : Radix.WideTag k)
    (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ (b n e H : ℕ) (C : ℝ), 0 < n ∧ 0 < e ∧ ∀ t : ℕ, 0 < t →
      Block k Δ 3 (b ^ t) (n * t) (e ^ t) (H ^ t) ((1 / 2) ^ t) C := by
  obtain ⟨b, n, e, K, c, he, p⟩ := beat sub reset tag Δ hΔ
  exact ⟨b, n, e, Block.fee K (1 / 2) c, 2 * c, p.steps, he, p.iterate hΔ he⟩

/-- Fix the degree scale and repetition count together so that restoring
the core fits the next round's budgets. -/
theorem plan (sub : SubroundRule k) (reset : ResetRule k) (tag : Radix.WideTag k)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (C d₀ : ℕ) :
    ∃ s : Plan, s.C = C ∧ d₀ ≤ s.d ∧ s.Fits ∧ 0 < s.v ∧ 0 < s.p ∧
      (s.p : ℝ) ≤ s.v * (1 + δ / 3) ∧ Block k s.c 3 s.b s.n s.e s.K s.ρ s.loss := by
  obtain ⟨b, n, e, H, B, _, _, run⟩ := beats sub reset tag (C + 12) (by omega)
  obtain ⟨d, v, p, hlarge, hv, hp, hvp, hb, hK, hm, hq, ha⟩ :=
    choose_restart (C + 12) e b H (d₀ + C + 12) (↑(10000 * (C + 1) : ℕ)) B δ
      (by positivity) (run 1 (by decide)).loss hδ hd
  let s : Plan := ⟨C, d, v, p, b ^ (2 * v), n * (2 * v), e ^ (2 * v), H ^ (2 * v), B⟩
  have grow : d < s.D := Nat.lt_two_pow_self
  have fits : s.Fits := ⟨(show C + 12 ≤ s.D by omega), hK, hb, hm, hq, ha⟩
  exact ⟨s, rfl, show d₀ ≤ d by omega, fits, hv, hp, hvp, run (2 * v) (by omega)⟩

end Unification.OmegaNetworks.Rounds.Contraction
end

/-! # Reuse one old label to program a station or a relay -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
open Coloring Chain.Frame
open scoped Classical

variable {F : Type} (S : Scheme F)

abbrev terminal (e : ℕ) := Format.pair .bit (.pair .bit (.pair (.addr 3) (.addr (1 + e))))

abbrev script := Format.pair .bit (.pair (.pair (.addr S.ℓ) (.addr S.k)) (.vec (1 + S.e) (terminal S.e)))

theorem script_width : (script S).width = 1 + ((S.ℓ + S.k) + 2 ^ (1 + S.e) * (1 + (1 + (3 + (1 + S.e))))) := by
  simp only [script, terminal, Format.width_pair, Format.width_addr, Format.width_vec]
  rw [Format.width_bit, Format.width_addr]

abbrev Script := (script S).obj

namespace Script
variable {S} (a : Script S)

def vacant (S : Scheme F) : Script S := (false, (0, 0), fun _ => (false, false, 0, 0))

def dir {e : ℕ} (j : B (1 + e)) := ((pair e).symm j).1

def channel {e : ℕ} (j : B (1 + e)) := ((pair e).symm j).2

def size (i : B (1 + S.e)) :=
  if (a.2.2 i).1 then (S.decode a.2.1.1).width a.2.1.2 (channel i) else 0

def peer (i : B (1 + S.e)) : Option (B 3 × B 0 × B (1 + S.e)) :=
  if (a.2.2 i).2.1 then some ((a.2.2 i).2.2.1, 0, (a.2.2 i).2.2.2) else none

/-- A total reader lets the decoder use an ordinary integer offset. -/
def read (z : ∀ i, Fin (size a i) → Bool) (j : B (1 + S.e)) (n : ℕ) :=
  if h : n < size a j then z j ⟨n, h⟩ else false

variable [Field F]

def test (z : B (1 + S.e) → ℕ → Bool) : F :=
  let p := S.decode a.2.1.1
  let k := a.2.1.2
  if a.1 then p.value k (fun j i => z (pair S.e (p.direction k j, j)) i.val)
  else if ∀ j n, n < size a (pair S.e (true, j)) →
    z (pair S.e (true, j)) n = z (pair S.e (false, j)) n then 1 else 0

def pattern : Pattern F 3 0 (1 + S.e) where
  width _ := size a
  direction _ := dir
  peer _ := peer a
  value _ z := test a (read a z)

abbrev scheme (S : Scheme F) (m h : ℕ) : Scheme F :=
  ⟨m, 3, h, 0, 1 + S.e, (script S).width, fun i => pattern ((script S).serial.symm i)⟩

end Script

namespace Chain.Frame
variable [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame) {S} {r : S.format.obj} (p : S.Presentation r G)
  (index : V → V → B 3)
local notation "H" => C.graph

def token (v : G.V) : B S.ℓ × B S.k :=
  let t := p.vertex v
  ((r t.1).2 t.2.1, t.2.2)

def entry (v : V) (j : B (1 + S.e)) : (terminal S.e).obj :=
  if h : ∃ q, f.mark p q = (v, j) then
    match (opposite H h.choose).map (f.mark p) with
    | some (w, i) => (true, true, index v w, i)
    | none => (true, false, 0, 0)
  else (false, false, 0, 0)

def encode (v : V) : Script S :=
  (decide (v ∈ Set.range C.owner), Function.extend C.owner (token p) (fun _ => (0, 0)) (f.root v),
    f.entry p index v)

theorem token_eq (v : V) (u : G.V) (hu : f.root v = C.owner u) :
    (f.encode p index v).2.1 = token p u := by
  unfold encode
  rw [hu, f.one.extend_apply]

theorem entry_eq (hd : p.Directed) (q : (H).End) :
    f.entry p index ((H).station q) (f.lane p q) =
      match (opposite H q).map (f.mark p) with
      | some (w, i) => (true, true, index ((H).station q) w, i)
      | none => (true, false, 0, 0) := by
  have h : ∃ z, f.mark p z = ((H).station q, f.lane p q) := ⟨q, rfl⟩
  rw [entry, dite_eq_left h, f.contacts p hd (q' := q) h.choose_spec]

theorem marked (v : V) (j : B (1 + S.e)) :
    (f.entry p index v j).1 = true ↔ ∃ q, f.mark p q = (v, j) := by
  unfold entry
  split
  · rename_i h
    split <;> exact iff_of_true rfl h
  · exact iff_of_false Bool.false_ne_true (by assumption)

theorem old_at (q : (H).End) : (f.old p q).1.1 = p.vertex (G.station (f.ref q)) := by
  unfold old
  obtain ⟨⟨u, i⟩, he⟩ := G.portEquiv.surjective (f.ref q)
  rw [← he, Scheme.Seating.ends_at, G.station_port]; rfl

theorem dir_lane (q : (H).End) : Script.dir (f.lane p q) = q.isRight :=
  congrArg Prod.fst ((pair S.e).symm_apply_apply _)

theorem length (q : (H).End) :
    Script.size (f.encode p index ((H).station q)) (f.lane p q) = S.width r (f.old p q).1 := by
  have active := (f.marked p index _ _).mpr ⟨q, rfl⟩
  change ((f.encode p index ((H).station q)).2.2 (f.lane p q)).1 = true at active
  rw [Script.size, ite_eq_left active, f.token_eq p index _ _ (f.anchor q)]
  unfold Scheme.width Scheme.pattern token
  rw [old_at]
  simp only [Script.channel, lane, Equiv.symm_apply_apply]

theorem ordinal (q : (H).End) :
    f.offset p q < Script.size (f.encode p index ((H).station q)) (f.lane p q) := by
  rw [length]; exact (f.old p q).2.isLt

theorem used (hd : p.Directed) (v : V) (j : B (1 + S.e)) (n : ℕ)
    (hn : n < Script.size (f.encode p index v) j) :
    ∃ q, f.mark p q = (v, j) ∧ f.offset p q = n := by
  have ha : (f.entry p index v j).1 = true := by
    by_contra h
    simp [Script.size, encode, h] at hn
  obtain ⟨q, hq⟩ := (f.marked p index v j).mp ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
  rw [length] at hn
  exact f.covers p hd q n hn

theorem peer_used {v : V} {j : B (1 + S.e)}
    (hn : Script.peer (f.encode p index v) j ≠ none) : ∃ q, f.mark p q = (v, j) := by
  by_contra h
  simp [Script.peer, encode, entry, h] at hn

end Chain.Frame
end Unification.OmegaNetworks.Assembly.Restore
end

/-! # Checking the truth table of a restored station -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore.Chain.Frame
open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame) {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)
  (index : V → V → B 3)
local notation "H" => C.graph

theorem lane_pass (t : C.Turn) (b : Bool) :
    f.lane p (C.relay t b) = pair S.e (b, (p.toSeating.ends (f.fromTurn t)).1.2) := by
  rw [lane, C.side_relay t b, old, pass]

theorem offset_pass (t : C.Turn) (b : Bool) :
    f.offset p (C.relay t b) = (p.toSeating.ends (f.fromTurn t)).2.val := by
  rw [offset, old, pass]

def listener (z : B (1 + S.e) → ℕ → Bool) (q : (H).End) := z (f.lane p q) (f.offset p q)

private theorem relay_test (hd : p.Directed) (v : V) (hv : v ∉ Set.range C.owner)
    (z : B (1 + S.e) → ℕ → Bool) :
    (∀ j n, n < Script.size (f.encode p index v) (pair S.e (true, j)) →
      z (pair S.e (true, j)) n = z (pair S.e (false, j)) n) ↔
    ∀ t, C.joint t = v → f.listener p z (C.relay t true) = f.listener p z (C.relay t false) := by
  constructor
  · intro hs t ht
    have hn := f.ordinal p index (C.relay t true)
    rw [C.station_relay, ht, lane_pass, offset_pass] at hn
    simp only [listener, lane_pass, offset_pass]
    exact hs _ _ hn
  · intro hs j n hn
    obtain ⟨q, hq, hm⟩ := f.used p index hd v _ _ hn
    obtain ⟨he, hl⟩ := Prod.mk.inj hq
    rcases C.cases_end q with ⟨i, rfl⟩|⟨t, b, rfl⟩
    · exact (hv ⟨_, (C.station_original i).symm.trans he⟩).elim
    rw [C.station_relay] at he
    rw [lane_pass] at hl
    rw [offset_pass] at hm
    obtain ⟨_, hj⟩ := Prod.mk.inj ((pair _).injective hl)
    simpa only [listener, lane_pass, offset_pass, hj, hm] using hs t he

theorem eval_script (hd : p.Directed) (v : V) (z : B (1 + S.e) → ℕ → Bool) :
    Script.test (f.encode p index v) z = value H v (f.listener p z) := by
  rw [C.test]
  by_cases hv : v ∈ Set.range C.owner
  · obtain ⟨u, rfl⟩ := hv
    have no (t : C.Turn) : C.joint t ≠ C.owner u := by
      intro he; exact f.away t (he.symm ▸ f.fix u)
    have empty (t : C.Turn) (ht : C.joint t = C.owner u) :
        f.listener p z (C.relay t true) = f.listener p z (C.relay t false) := (no t ht).elim
    rw [ite_eq_left empty, mul_one, prod_eq_single (⟨u, rfl⟩ : {w // C.owner w = C.owner u})]
    · have yes : (f.encode p index (C.owner u)).1 = true := decide_eq_true ⟨u, rfl⟩
      rw [Script.test, ite_eq_left yes, token_eq _ _ _ _ _ (f.fix u)]
      let a : S.LocalPin r (p.vertex u) → Bool := fun i =>
        z (pair S.e (S.direction r (p.vertex u, i.1), i.1)) i.2.val
      change S.table r (p.vertex u) a = _
      rw [p.sample]
      apply congrArg (Transcript.sample (G.table u))
      funext i
      change a (p.pin u i) = f.listener p z (C.original (G.portEquiv ⟨u, i⟩))
      rw [listener, lane, offset, C.side_original, old, orig, ← hd, Scheme.Seating.ends_at]
      rfl
    · exact fun i _ hi => (hi (Subtype.ext (f.one i.property))).elim
    · simp
  · have no : ¬(f.encode p index v).1 = true := by simpa [encode] using hv
    have eq : (∏ w : {w // C.owner w = v}, value G w (f.listener p z ∘ C.original)) = 1 :=
      prod_eq_one fun i _ => (hv ⟨i.val, i.property⟩).elim
    rw [eq, one_mul, Script.test, ite_eq_right no]
    exact if_congr (f.relay_test p index hd v hv z) rfl rfl

end Unification.OmegaNetworks.Assembly.Restore.Chain.Frame
end

/-! # Reading the directed chains from their local records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame) {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)
  {m h : ℕ} (out : (Script.scheme S m h).format.obj)
local notation "H" => C.graph
local notation "U" => Script.scheme S m h

structure Written where
  vertex : V ↪ (U).Vtx
  index : V → V → B 3
  dir : p.Directed
  code : ∀ v, (U).pattern out (vertex v) = Script.pattern (f.encode p index v)
  idle : ∀ v ∉ Set.range vertex, (U).pattern out v = Script.pattern (Script.vacant S)
  nav : ∀ (i : C.Edge) (b : Bool),
    let v := endpoint H i b
    let w := endpoint H i (!b)
    ((out (vertex v).1).1 (index v w), (vertex v).2.1, 0) = vertex w

namespace Written
variable {f p out} (a : Written f p out)

def span (q : (H).End) : (U).Span := (a.vertex ((H).station q), f.lane p q)

theorem width (v : V) (j : B (1 + S.e)) :
    (U).width out (a.vertex v, j) = Script.size (f.encode p a.index v) j := by
  unfold Scheme.width; rw [a.code]; rfl

theorem size (q : (H).End) : (U).width out (a.span q) = S.width r (f.old p q).1 := by
  unfold span; rw [width, Chain.Frame.length]

theorem side (q : (H).End) : (U).direction out (a.span q) = q.isRight := by
  unfold span Scheme.direction; rw [a.code]
  exact f.dir_lane p q

def address (v : V) (i : (H).Port v) : (U).LocalPin out (a.vertex v) :=
  let e := (H).portEquiv ⟨v, i⟩
  ⟨f.lane p e, ⟨f.offset p e, by
    rw [a.width]
    exact (f.ordinal p a.index e).trans_eq (congrArg (fun w => Script.size (f.encode p a.index w) (f.lane p e)) ((H).station_port ⟨v, i⟩))⟩⟩

theorem bijective (v : V) : Function.Bijective (a.address v) := by
  constructor
  · intro i j he
    have ht : (H).portEquiv ⟨v, i⟩ = (H).portEquiv ⟨v, j⟩ := by
      apply f.mark_inj p _ (congrArg (fun z => z.2.val) he)
      refine Prod.ext ?_ (congrArg Sigma.fst he)
      exact ((H).station_port ⟨v, i⟩).trans ((H).station_port ⟨v, j⟩).symm
    exact eq_of_heq (Sigma.mk.inj ((H).portEquiv.injective ht)).2
  · rintro ⟨j, n⟩
    obtain ⟨e, he, hn⟩ := f.used p a.index a.dir v j n.val (n.isLt.trans_eq (a.width v j))
    obtain ⟨hv, hj⟩ := Prod.mk.inj he
    obtain ⟨⟨u, i⟩, rfl⟩ := (H).portEquiv.surjective e
    rw [Diagram.station_port] at hv
    change u = v at hv
    subst u
    exact ⟨i, Sigma.ext hj ((Fin.heq_ext_iff (congrArg (fun j => (U).width out (a.vertex v, j)) hj)).mpr hn)⟩

private theorem eval_pattern (b : Script S) (q : Pattern F 3 0 (1 + S.e)) (hq : q = Script.pattern b)
    (j : B 0) (x : ∀ i, Fin (q.width j i) → Bool) :
    q.value j x = Script.test b (fun i n => if h : n < q.width j i then x i ⟨n, h⟩ else false) :=
  by subst q; rfl

def seating : (U).Seating out H where
  vertex := a.vertex
  pin v := Equiv.ofBijective _ (a.bijective v)
  cover q := by
    by_contra hv
    have hn := Nat.zero_lt_of_lt q.2.isLt
    unfold Scheme.width at hn
    rw [a.idle _ hv] at hn
    exact Nat.not_lt_zero _ hn
  sample v x := by
    let z (i : B (1 + S.e)) (n : ℕ) :=
      if t : n < (U).width out (a.vertex v, i) then x ⟨i, ⟨n, t⟩⟩ else false
    have hw : (U).table out (a.vertex v) x = Script.test (f.encode p a.index v) z :=
      eval_pattern _ _ (a.code v) _ (fun i j => x ⟨i, j⟩)
    rw [hw, f.eval_script p a.index a.dir]
    apply congrArg (Transcript.sample ((H).table v))
    funext i
    change z (a.address v i).1 (a.address v i).2.val = x (a.address v i)
    unfold z
    rw [dite_eq_left (a.address v i).2.isLt]
  vacant v hv x := by
    unfold Scheme.table
    rw [eval_pattern _ _ (a.idle v hv)]
    simp [Script.test, Script.vacant, Script.size]

theorem ends (q : (H).End) :
    (a.seating.ends q).1 = a.span q ∧ (a.seating.ends q).2.val = f.offset p q := by
  obtain ⟨⟨v, i⟩, rfl⟩ := (H).portEquiv.surjective q
  rw [Scheme.Seating.ends_at, span, Diagram.station_port]
  exact ⟨rfl, rfl⟩

end Written
end Unification.OmegaNetworks.Assembly.Restore
end

/-! # Recovering all internal and exposed spans from the short record -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore.Written
open Coloring Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} {f : C.Frame} {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G}
  {m h : ℕ} {out : (Script.scheme S m h).format.obj} (a : Written f p out)
local notation "H" => C.graph
local notation "U" => Script.scheme S m h

theorem peer (q : (H).End) : (U).peer out (a.span q) = (opposite H q).map a.span := by
  unfold Scheme.peer span
  rw [a.code]
  change (Script.peer (f.encode p a.index ((H).station q)) (f.lane p q)).map _ = _
  let pin (v : (terminal S.e).obj) : Option (B 3 × B 0 × B (1 + S.e)) :=
    if v.2.1 then some (v.2.2.1, 0, v.2.2.2) else none
  change (pin (f.entry p a.index ((H).station q) (f.lane p q))).map _ = _
  rw [f.entry_eq p a.index a.dir q]
  rcases either q with ⟨i, rfl⟩|⟨e, b, rfl⟩
  · cases i <;> rfl
  rw [opposite_tip]
  change some (((out (a.vertex ((H).station (tip H e b))).1).1
      (a.index ((H).station (tip H e b)) ((H).station (tip H e (!b)))),
      (a.vertex ((H).station (tip H e b))).2.1, 0), _) =
      some (a.vertex ((H).station (tip H e (!b))), _)
  rw [station_tip, station_tip, a.nav]
  rfl

private theorem source {q : (U).Span} (he : (U).peer out q ≠ none) :
    ∃ z, a.span z = q := by
  obtain ⟨v, j⟩ := q
  unfold Scheme.peer at he
  by_cases hv : v ∈ Set.range a.vertex
  · obtain ⟨z, rfl⟩ := hv
    rw [a.code] at he
    have hj : Script.peer (f.encode p a.index z) j ≠ none := by
      intro ht
      apply he
      change (Script.peer (f.encode p a.index z) j).map _ = none
      rw [ht]; rfl
    obtain ⟨q, hq⟩ := f.peer_used p a.index hj
    exact ⟨q, congrArg (fun t => (a.vertex t.1, t.2)) hq⟩
  · rw [a.idle _ hv] at he
    exact (he rfl).elim

theorem internal_size (e : C.Edge) (b : Bool) :
    (U).width out (a.span (tip H e b)) = S.width r (p.wirePin e.1 false).1 := by
  rw [a.size, old_tip]
  cases f.leg e b
  · rfl
  · exact (p.proper _ _ (p.internal _).1).2.1.symm

theorem offset_tip (e : C.Edge) (b : Bool) :
    f.offset p (tip H e b) = (p.wirePin e.1 false).2.val := by
  rw [offset, old_tip]
  cases f.leg e b
  · rfl
  · exact (p.internal _).2.symm

include a in
theorem proper : (U).Proper out := by
  intro i j he
  obtain ⟨q, rfl⟩ := a.source (q := i) (by rw [he]; simp)
  rw [peer] at he
  rcases either q with ⟨k, rfl⟩|⟨e, b, rfl⟩
  · cases k <;> cases he
  rw [opposite_tip, Option.map_some, Option.some.injEq] at he
  subst j
  rw [peer, opposite_tip, Bool.not_not, a.internal_size, a.internal_size, a.side, a.side, side_tip, side_tip]
  exact ⟨rfl, rfl, by cases b <;> decide⟩

def presentation : (U).Presentation out H where
  toSeating := a.seating
  proper := a.proper
  internal e := by
    change (U).Joins out (a.seating.ends (tip H e false)) (a.seating.ends (tip H e true))
    constructor
    · rw [(a.ends _).1, (a.ends _).1, peer, opposite_tip]; rfl
    · rw [(a.ends _).2, (a.ends _).2, offset_tip, offset_tip]
  input i := by rw [(a.ends _).1, peer]; rfl
  output i := by rw [(a.ends _).1, peer]; rfl

theorem directed : a.presentation.Directed := by
  intro t
  exact (congrArg ((U).direction out) (a.ends t).1).trans (a.side t)

end Unification.OmegaNetworks.Assembly.Restore.Written
end

section
/-!
# Cost scales for payload movement

The address length occurs in the cost per host and contact.
The charges per span and per payload bit use only short widths.
-/

namespace Unification.OmegaNetworks.Assembly.Shipment
open BatchDescent.Phase

structure Size where
  m : ℕ
  V : ℕ
  k : ℕ
  m' : ℕ
  V' : ℕ
  k' : ℕ
  p : ℕ
  l : ℕ
  n : ℕ
  W : ℕ
  w : ℕ
  v : ℕ

namespace Size
variable (i : Size)
abbrev outer := 1000 + i.W + i.k + i.k'
abbrev short := 1000 + i.W + i.k + i.k' + i.p + i.l + i.n
abbrev long := i.short + i.m + i.m' + i.w + i.v
abbrev hosts := 2 ^ i.m + 2 ^ i.m'
abbrev links := i.hosts * 2 ^ i.p
abbrev slots := i.links * 2 ^ i.n
abbrev volume := i.V + i.V'
abbrev q := max i.k i.k'
abbrev height := PeerLayout.height i.m i.k i.m' i.k' i.p
abbrev bound (s : ℕ) := i.links * i.long ^ s + i.slots * i.short ^ s

theorem outer_two : 2 ≤ i.outer := by unfold outer; omega
theorem outer_le : i.outer ≤ i.short := by unfold outer short; omega
theorem two : 2 ≤ i.short := by unfold short; omega
theorem le_long : i.short ≤ i.long := by unfold long; omega
theorem two_long : 2 ≤ i.long := i.two.trans i.le_long

end Size

abbrev Short := Poly Size.short
abbrev Long := Poly Size.long
def Work (f : Size → ℕ) := ∃ s : ℕ, ∀ i, f i ≤ i.bound s

variable {f g : Size → ℕ}
theorem Short.long (h : Short f) : Long f := h.grow Size.le_long

theorem num (s : ℕ) : Short (fun _ => s) := Poly.const Size.two s
theorem k : Short Size.k := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem k' : Short Size.k' := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem q : Short Size.q := (k.add k').mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
theorem p : Short Size.p := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem l : Short Size.l := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem n : Short Size.n := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem rate : Short Size.W := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem m : Long Size.m := Poly.of_le Size.two_long (fun i => by unfold Size.long; omega)
theorem m' : Long Size.m' := Poly.of_le Size.two_long (fun i => by unfold Size.long; omega)
theorem w : Long Size.w := Poly.of_le Size.two_long (fun i => by unfold Size.long; omega)
theorem v : Long Size.v := Poly.of_le Size.two_long (fun i => by unfold Size.long; omega)

namespace Work

theorem mono (hf : Work f) (h : ∀ i, g i ≤ f i) : Work g :=
  let ⟨s, hs⟩ := hf
  ⟨s, fun i => (h i).trans (hs i)⟩

theorem add (hf : Work f) (hg : Work g) : Work (fun i => f i + g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨max s t + 1, fun i => (Nat.add_le_add (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.two_long ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.two ..))

theorem mul (hf : Work f) (hg : Short g) : Work (fun i => f i * g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg.bound
  refine ⟨s + t, fun i => (Nat.mul_le_mul (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_mul, mul_assoc i.links, mul_assoc i.slots, pow_add, pow_add]
  gcongr
  exact i.le_long

theorem scale (hf : Work f) (hg : Short g) : Work (fun i => g i * f i) :=
  (hf.mul hg).mono fun _ => (mul_comm ..).le

theorem links (hf : Long f) : Work (fun i => i.links * f i) :=
  let ⟨s, hs⟩ := hf.bound
  ⟨s, fun i => (Nat.mul_le_mul_left _ (hs i)).trans (Nat.le_add_right ..)⟩

theorem slots : Work Size.slots := ⟨0, fun i => by simp only [Size.bound, pow_zero, mul_one]; omega⟩
end Work

/-- An exterior bit only pays for the two payload depths and the routing price. -/
abbrev Outer := Poly Size.outer

theorem outer_num (s : ℕ) : Outer (fun _ => s) := Poly.const Size.outer_two s
theorem outer_k : Outer Size.k := Poly.of_le Size.outer_two (fun i => by unfold Size.outer; omega)
theorem outer_k' : Outer Size.k' := Poly.of_le Size.outer_two (fun i => by unfold Size.outer; omega)
theorem outer_q : Outer Size.q :=
  (outer_k.add outer_k').mono fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
theorem outer_rate : Outer Size.W := Poly.of_le Size.outer_two (fun i => by unfold Size.outer; omega)

def Heavy (f : Size → ℕ) := ∃ s : ℕ, ∀ i, f i ≤ i.bound s + i.volume * i.outer ^ s

theorem Work.heavy (h : Work f) : Heavy f :=
  let ⟨s, hs⟩ := h
  ⟨s, fun i => (hs i).trans (Nat.le_add_right ..)⟩

namespace Heavy
theorem mono (hf : Heavy f) (h : ∀ i, g i ≤ f i) : Heavy g :=
  let ⟨s, hs⟩ := hf
  ⟨s, fun i => (h i).trans (hs i)⟩

theorem add (hf : Heavy f) (hg : Heavy g) : Heavy (fun i => f i + g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨max s t + 1, fun i => (Nat.add_le_add (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_add_add_comm, add_add_add_comm (i.links * _ ^ s), ← mul_add, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.two_long ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.two ..)))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.outer_two ..))

theorem mul (hf : Heavy f) (hg : Outer g) : Heavy (fun i => f i * g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg.bound
  refine ⟨s + t, fun i => (Nat.mul_le_mul (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_mul, add_mul]
  simp only [mul_assoc, pow_add]
  gcongr
  · exact i.outer_le.trans i.le_long
  · exact i.outer_le

theorem scale (hf : Heavy f) (hg : Outer g) : Heavy (fun i => g i * f i) :=
  (hf.mul hg).mono fun _ => (mul_comm ..).le

theorem volume : Heavy Size.volume := ⟨0, fun i => by rw [pow_zero, mul_one]; exact Nat.le_add_left ..⟩
end Heavy
end Unification.OmegaNetworks.Assembly.Shipment
end

/-! # Counting the endpoint tables and fragment records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Shipment
open Coloring Finset
open scoped Classical

namespace Size
variable (i : Size)
abbrev bank := payloadBank i.m i.V i.k i.m' i.V' i.k'
abbrev channels := i.bank.channels i.q (2 ^ i.p)
abbrev endpts := i.bank.Endpoint i.q (2 ^ i.p)
abbrev gates := 2 ^ i.p * 2 ^ i.n

theorem levels : ∀ a, i.bank.depth a ≤ i.q := by
  rintro (a|a)
  · exact (Nat.lt_succ_iff.mp a.1.isLt).trans (le_max_left ..)
  · exact (Nat.lt_succ_iff.mp a.1.isLt).trans (le_max_right ..)

theorem rows : Fintype.card i.endpts ≤ (i.q + 1) ^ 2 * i.hosts := by
  change Fintype.card (Σ j : i.bank.Level i.q (2 ^ i.p), i.bank.AtDepth j.1.val) ≤ _
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : i.bank.Level i.q (2 ^ i.p), Fintype.card i.bank.Slot :=
      sum_le_sum fun _ _ => Fintype.card_subtype_le _
    _ = Fintype.card (i.bank.Level i.q (2 ^ i.p)) * Fintype.card i.bank.Slot := by simp
    _ ≤ (i.q + 1) * ((i.q + 1) * i.hosts) := Nat.mul_le_mul (i.bank.level_count ..) (bank_slots ..)
    _ = _ := by rw [pow_two, mul_assoc]

theorem sends : 2 ^ i.p ≤ i.gates := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
theorem receives : 2 ^ i.n ≤ i.gates := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
theorem gate_pos : 0 < i.gates := (Nat.two_pow_pos _).trans_le i.sends

theorem fragment : (Fragments.Input i.l i.p i.n).width ≤ i.gates * (i.l + (i.p + 3 * i.l)) := by
  simp only [Fragments.Input, Fragments.Entry, Intervals.span, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [mul_add i.gates]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ i.sends) (Nat.mul_le_mul i.receives ?_)
  omega

theorem item : (Payload.Script.item i.l i.p i.n).width ≤ i.gates * (i.l + (i.p + 3 * i.l) + i.l) := by
  rw [Payload.Script.item, Format.width_pair, Format.width_addr, mul_add i.gates]
  exact Nat.add_le_add i.fragment (Nat.le_mul_of_pos_left _ i.gate_pos)
end Size

theorem host_gates : Work (fun i => i.hosts * i.gates) :=
  Work.slots.mono (fun _ => (mul_assoc ..).symm.le)

theorem slot_gates : Work (fun i => Fintype.card i.bank.Slot * i.gates) :=
  (host_gates.scale (q.add (num 1))).mono fun _ =>
    (Nat.mul_le_mul_right _ (bank_slots ..)).trans_eq (mul_assoc ..)

theorem end_gates : Work (fun i => Fintype.card i.endpts * i.gates) :=
  (host_gates.scale ((q.add (num 1)).pow 2)).mono fun i =>
    (Nat.mul_le_mul_right _ i.rows).trans_eq (mul_assoc ..)

private theorem fixed_width {J : Type} [Fintype J] (A : Format) :
    (Fmt.pi (fun _ : J => A)).width = Fintype.card J * A.width := by simp

private theorem packed {f : Size → ℕ} (hf : Work (fun i => f i * i.gates)) :
    Work (fun i => f i * (Fragments.Input i.l i.p i.n).width) :=
  (hf.mul (l.add (p.add ((num 3).mul l)))).mono fun i =>
    (Nat.mul_le_mul_left _ i.fragment).trans_eq (mul_assoc ..).symm

theorem distribution :
    Work (fun i => i.bank.distributionCost i.q (2 ^ i.p) i.l i.p i.n) := by
  have ha : Work (fun i => (i.bank.records i.l i.p i.n).width) :=
    (packed slot_gates).mono (fun _ => (fixed_width _).le)
  have hb : Work (fun i => (i.bank.copies i.q (2 ^ i.p) i.l i.p i.n).width) :=
    (packed end_gates).mono (fun _ => (fixed_width _).le)
  have hc : Short (fun i => (100 + (i.n + 4 * i.l + 2 * i.p + i.q + 2)) ^ 118) :=
    ((num 100).add ((((n.add ((num 4).mul l)).add ((num 2).mul p)).add q).add (num 2))).pow 118
  refine ((ha.add (hb.scale (num 2))).scale (num 4)).add ?_
  refine ((end_gates.mul hc).scale (num 4)).mono fun i => ?_
  have e : 2 ^ max i.p i.n ≤ i.gates := by
    change 2 ^ max i.p i.n ≤ 2 ^ i.p * 2 ^ i.n
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
  rw [mul_left_comm _ 4, mul_assoc (Fintype.card i.endpts)]
  gcongr

end Unification.OmegaNetworks.Assembly.Shipment
end

/-! # Bounding the dyadic routing commands -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Shipment
open Coloring Finset
open scoped Classical

theorem height : Long Size.height := by
  have hm : Long (fun i => max i.m i.m') := (m.add m').mono fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  exact ((hm.add (Short.long (q.add (num 1)).clog)).add p.long).add (num 2).long

private theorem pow_height (i : Size) : 2 ^ i.height ≤ i.links * (8 * (i.q + 1)) := by
  have hm : 2 ^ max i.m i.m' ≤ i.hosts := by
    rcases max_choice i.m i.m' with h|h
    · rw [h]; exact Nat.le_add_right ..
    · rw [h]; exact Nat.le_add_left ..
  calc
    _ = 2 ^ max i.m i.m' * 2 ^ Nat.clog 2 (i.q + 1) * 2 ^ i.p * 4 := by
      unfold Size.height PeerLayout.height PeerLayout.bits; rw [pow_add, pow_add, pow_add]; rfl
    _ ≤ i.hosts * (2 * (i.q + 1)) * 2 ^ i.p * 4 := by gcongr; exact Transcript.pow_clog_le_twice (by omega)
    _ = _ := by unfold Size.links; ring

private theorem addresses {f : Size → ℕ} (hf : Long f) : Work (fun i => 2 ^ i.height * f i) :=
  (Work.links ((Short.long ((num 8).mul (q.add (num 1)))).mul hf)).mono fun i =>
    (Nat.mul_le_mul_right _ (pow_height i)).trans_eq (mul_assoc ..)

private theorem peers : Work (fun i => PeerLayout.size i.m i.k i.m' i.k' i.p i.l) := by
  have h := (((num 101).long.add ((num 5).long.mul height)).add l.long).pow 134
  exact (addresses h).scale ((num 16).mul (q.add (num 2)))

private theorem columns : Heavy (fun i => (Fmt.payload i.m i.V i.k).width) := by
  refine ((Heavy.volume.scale (outer_num 2)).scale (outer_k.add (outer_num 1))).mono fun i => ?_
  exact (Fmt.width_payload ..).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))

private theorem columns' : Heavy (fun i => (Fmt.payload i.m' i.V' i.k').width) := by
  refine ((Heavy.volume.scale (outer_num 2)).scale (outer_k'.add (outer_num 1))).mono fun i => ?_
  exact (Fmt.width_payload ..).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))

private theorem cap : Heavy (fun i => i.bank.capacity) :=
  (columns.add columns').mono (fun _ => (bank_capacity ..).le)

private theorem locals : Heavy (fun i => ∑ a, 2 ^ i.channels.localWidth a) :=
  ((cap.scale (outer_num 2)).scale (outer_q.add (outer_num 1))).mono fun i => i.bank.local_volume i.q (2 ^ i.p)

private theorem labels : Work (fun i => ∑ a, 2 ^ i.channels.count a * i.channels.count a) := by
  refine ((addresses height).scale (q.add (num 1))).mono fun i => ?_
  calc
    _ ≤ ∑ _a : i.bank.Level i.q (2 ^ i.p), 2 ^ i.height * i.height := by
      refine sum_le_sum fun j _ => ?_
      have h := PeerLayout.count_bound le_rfl j
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) h
    _ = Fintype.card (i.bank.Level i.q (2 ^ i.p)) * (2 ^ i.height * i.height) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (i.bank.level_count ..)

/-- Charge a pointer to the larger of the requested and local widths.
Only the latter branch can involve the exterior-bit count. -/
private theorem split_bound {A D : Format} (S : Channels A D) (j k : ℕ)
    (hk : ∀ i, S.localWidth i ≤ k) :
    S.expandCost (fun _ => j) ≤ 4 * (Fintype.card S.I * 2 ^ j * (100 + 4 * j) ^ 101 +
      (∑ i, 2 ^ S.localWidth i) * (100 + 4 * k) ^ 101 + (∑ i, 2 ^ S.count i * S.count i) + D.width) := by
  have step (i : S.I) : Channels.pointerCost j (S.localWidth i) ≤
      4 * (2 ^ j * (100 + 4 * j) ^ 101 + 2 ^ S.localWidth i * (100 + 4 * k) ^ 101) := by
    unfold Channels.pointerCost
    apply Nat.mul_le_mul_left
    rcases le_total (S.localWidth i) j with h|h
    · rw [max_eq_left h]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans (Nat.le_add_right ..)
    · rw [max_eq_right h]
      have := hk i
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans (Nat.le_add_left ..)
  have ht := sum_le_sum (s := univ) (fun i _ => step i)
  simp only [← mul_sum, sum_add_distrib, ← sum_mul, sum_const, card_univ, smul_eq_mul] at ht
  rw [← mul_assoc (2 ^ j), mul_comm (2 ^ j) (Fintype.card S.I)] at ht
  let U := Format.pair (Fmt.pi (fun i => Perm (S.count i))) (Fmt.raw D.pins)
  change (∑ i, Channels.pointerCost j (S.localWidth i)) + 4 * U.width ≤ _
  rw [show U.width = (∑ i, 2 ^ S.count i * S.count i) + D.width by simp [U]]
  omega

private theorem expand : Heavy (fun i => i.channels.expandCost (fun _ => i.n)) := by
  have ha : Work (fun i => Fintype.card i.channels.I * 2 ^ i.n) :=
    end_gates.mono fun i => Nat.mul_le_mul_left _ i.receives
  have hj := ha.mul (((num 100).add ((num 4).mul n)).pow 101)
  have ht := ((outer_num 100).add ((outer_num 4).mul (outer_q.add (outer_num 1)))).pow 101
  refine ((((hj.heavy.add (locals.mul ht)).add labels.heavy).add columns').scale (outer_num 4)).mono fun i => ?_
  exact split_bound i.channels _ _ (fun j => Nat.succ_le_succ (i.levels j.2.val))

theorem command : Heavy (fun i => Payload.Script.commandCost i.m i.V i.k i.m' i.V' i.k' (2 ^ i.p) i.p i.l i.n) :=
  (distribution.heavy.add (peers.heavy.add (columns'.scale ((outer_num 8000).mul
    (outer_k'.add (outer_num 2)))))).add expand

end Unification.OmegaNetworks.Assembly.Shipment
end

/-!
# Uniform cost of moving exterior payloads

The cost per payload bit is polynomial in the short widths. The
full host addresses occur only in a term charged per contact.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Shipment
open Coloring

namespace Size
variable (i : Size)
abbrev cap := (Payload.Script.item i.l i.p i.n).width + i.v
def control := Payload.Script.cost i.m i.k i.m' i.k' i.p i.l i.cap
  (i.W * (2 ^ i.m * i.cap)) (i.W * (2 ^ i.m' * i.cap))
def payload := 500000 * ((102 + i.q) ^ 8 + i.W) * (i.q + 1) ^ 2*
  (1 + i.volume + 2 ^ i.p * i.hosts * (i.v + i.w + 1))

theorem links_pos : 0 < i.links := by unfold links hosts; positivity
theorem host_links : i.hosts ≤ i.links := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

end Size

private theorem names {f : Size → ℕ} (h : Long f) : Work (fun i => i.hosts * f i) :=
  (Work.links h).mono fun i => Nat.mul_le_mul_right _ i.host_links

private theorem threshold : Work (fun i => i.hosts * i.cap) := by
  have g := ((l.add (p.add ((num 3).mul l))).add l)
  refine ((host_gates.mul g).add (names v)).mono fun i => ?_
  unfold Size.cap
  rw [mul_add]
  exact Nat.add_le_add_right ((Nat.mul_le_mul_left _ i.item).trans_eq (mul_assoc ..).symm) _

private theorem control : Work Size.control := by
  have mail : Work (fun i => i.W * (2 ^ i.m * i.cap) + i.W * (2 ^ i.m' * i.cap)) :=
    (threshold.scale rate).mono fun i => by unfold Size.hosts; rw [add_mul, mul_add i.W]
  have cost := (((((num 101).long.add m).add m').add l.long).add k'.long).pow 60
  have prep : Work (fun i => i.hosts * (i.cap + (101 + i.m + i.m' + i.l + i.k') ^ 60)) :=
    (threshold.add (names cost)).mono fun _ => by rw [mul_add]
  have shift : Work (fun i => 2 ^ (i.m + i.p) * (i.m' + i.p)) := by
    refine (Work.links (m'.add p.long)).mono fun i => ?_
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  exact ((mail.add prep).add shift).scale ((num 50000).mul ((k.add k').add (num 2)))

private theorem payload : Heavy Size.payload := by
  have one : Work (fun _ => 1) := (Work.links (num 1).long).mono (fun i => by rw [mul_one]; exact i.links_pos)
  have long : Work (fun i => 2 ^ i.p * i.hosts * (i.v + i.w + 1)) := by
    refine (Work.links ((v.add w).add (num 1).long)).mono fun i => ?_
    rw [mul_comm (2 ^ i.p) i.hosts]
  exact ((one.heavy.add Heavy.volume).add long.heavy).scale
    (((outer_num 500000).mul ((((outer_num 102).add outer_q).pow 8).add outer_rate)).mul
      ((outer_q.add (outer_num 1)).pow 2))

theorem total : Heavy (fun i => i.control +
    Payload.Script.commandCost i.m i.V i.k i.m' i.V' i.k' (2 ^ i.p) i.p i.l i.n + i.payload) :=
  (control.heavy.add command).add payload

end Unification.OmegaNetworks.Assembly.Shipment

namespace Unification.OmegaNetworks.Rounds.Contraction.Prices
open Assembly

theorem shipment_le : ∃ K : ℕ, ∀ (F : Type) [Field F] (W : Prices F)
    (size m V k m' V' k' p l n : ℕ),
    let s := 1000 + W.W + k + k' + p + l + n
    let t := s + m + m' + W.w + W.w ^ W.power
    W.shipment size m V k m' V' k' p l n ≤
      4 * size + (2 ^ m + 2 ^ m') * 2 ^ p * (t ^ K + 2 ^ n * s ^ K) + (V + V') * (1000 + W.W + k + k') ^ K := by
  obtain ⟨j, h⟩ := Shipment.total
  refine ⟨j, ?_⟩
  intro F _ W size m V k m' V' k' p l n s t
  let i : Shipment.Size := ⟨m, V, k, m', V', k', p, l, n, W.W, W.w, W.w ^ W.power⟩
  change 4 * size + (i.control + Payload.Script.commandCost m V k m' V' k' (2 ^ p) p l n) + i.payload ≤ _
  rw [add_assoc]
  refine (Nat.add_le_add_left (h i) _).trans_eq ?_
  change 4 * size + (i.links * t ^ j + i.links * 2 ^ n * s ^ j + (V + V') * i.outer ^ j) = 4 * size + i.links * (t ^ j + 2 ^ n * s ^ j) + (V + V') * i.outer ^ j
  ring

theorem shipment_bound : ∃ K : ℕ, ∀ (F : Type) [Field F] (W : Prices F)
    (size m V k m' V' k' p l n : ℕ),
    let s := 1000 + W.W + k + k' + p + l + n
    let t := s + m + m' + W.w + W.w ^ W.power
    W.shipment size m V k m' V' k' p l n ≤
      4 * size + (2 ^ m + 2 ^ m') * 2 ^ p * (t ^ K + 2 ^ n * s ^ K) + (V + V') * s ^ K := by
  obtain ⟨K, h⟩ := shipment_le
  refine ⟨K, ?_⟩
  intro F _ W size m V k m' V' k' p l n s t
  have he : 1000 + W.W + k + k' ≤ s := by unfold s; omega
  exact (h F W size m V k m' V' k' p l n).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he K)) _)

end Unification.OmegaNetworks.Rounds.Contraction.Prices
end
