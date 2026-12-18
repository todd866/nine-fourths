-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PricePanels
import Unification.OmegaNetworks.PriceGroupRate
import Unification.OmegaNetworks.PriceTerminal

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Detecting the child that carries the exterior

Only seat zero of each grouped input can carry exterior bits. If
even one exterior bit survives, the two lists identify a unique
child. The controller needs only short labels to find that child.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Payload
open Assembly Coloring Packing
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {G H : Diagram F x y}
  {S U : Scheme F} {r : S.format.obj} {t : U.format.obj}
  (p : S.Presentation r G) (q : U.Presentation t H) {z : ℕ}
  (child : B U.m ≃ B S.m × B z) (outer : Bool ↪ B U.e)

def border (S : Scheme F) (a : B S.ℓ) (j : B S.k) (s : B S.e) :=
  if (S.decode a).peer j s = none then (S.decode a).width j s else 0

omit [Field F] in
theorem border_eq (S : Scheme F) (r : S.format.obj) (s : S.Span) :
    border S ((r s.1.1).2 s.1.2.1) s.1.2.2 s.2 = S.borderLen r s := by
  simp only [border, Scheme.borderLen, Scheme.width, Scheme.pattern, Scheme.peer, Option.map_eq_none_iff]

def Centered := ∀ i : slots x ⊕ slots y, (p.vertex (portEnd G i)).2.2 = 0

structure Family (S U : Scheme F) (z : ℕ) where
  child : B U.m ≃ B S.m × B z
  outer : Bool ↪ B U.e
  height : S.h = U.h

namespace Family
variable (A : Family S U z)

abbrev block (i : B S.h) : B U.h := Fin.cast (congrArg (2^·) A.height) i

def labels (t : U.format.obj) (v : B S.m) (i : B S.h) (j : B z) : B U.ℓ :=
  (t (A.child.symm (v, j))).2 (A.block i)

def pick (b : B z → B U.ℓ) : B z :=
  if h : ∃ j s, 0 < border U (b j) 0 (A.outer s) then h.choose else 0

def shift (r : S.format.obj) (t : U.format.obj) (i : S.Span) : U.Span :=
  ((A.child.symm (i.1.1, A.pick (A.labels t i.1.1 i.1.2.1)), A.block i.1.2.1, 0), A.outer (S.direction r i))

end Family

variable {p q child outer} {A : Family S U z} (f : Retains p q A.child A.outer) (hc : Centered p)

include f

theorem Retains.block (i : slots x ⊕ slots y) :
    (q.boundary i).val.1.1.2.1 = A.block (p.boundary i).val.1.1.2.1 := by
  obtain ⟨w, c⟩ := f i
  rw [c.owns i rfl, owner]
  exact Fin.ext c.block

include hc

theorem Retains.station (i j : slots x ⊕ slots y)
    (hm : (A.child (q.boundary i).val.1.1.1).1 = (A.child (q.boundary j).val.1.1.1).1)
    (hb : (q.boundary i).val.1.1.2.1 = (q.boundary j).val.1.1.2.1) :
    (q.boundary i).val.1.1 = (q.boundary j).val.1.1 := by
  rw [f.parent, f.parent, owner, owner] at hm
  rw [f.block, f.block, owner, owner] at hb
  have he : portEnd G i = portEnd G j :=
    p.vertex.injective (Prod.ext hm (Prod.ext (Fin.ext (congrArg (fun j : B U.h => j.val) hb)) ((hc i).trans (hc j).symm)))
  obtain ⟨w, c⟩ := f j
  rw [c.owns j rfl, c.owns i he]

theorem Retains.channel (i : slots x ⊕ slots y) :
    let u := (p.boundary i).val.1.1
    A.pick (A.labels t u.1 u.2.1) = (A.child (q.boundary i).val.1.1.1).2 := by
  intro u
  let I := (q.boundary i).val.1
  let v := I.1.1
  let J (j : B z) (s : Bool) : U.Span := ((A.child.symm (u.1, j), A.block u.2.1, 0), A.outer s)
  have hit : J (A.child v).2 i.isRight = I := by
    have eq : (u.1, (A.child v).2) = A.child v := Prod.ext (f.parent i).symm rfl
    obtain ⟨w, c⟩ := f i
    unfold J
    rw [eq, Equiv.symm_apply_apply]
    change ((I.1.1, A.block u.2.1, 0), _) = I
    have ht := c.owns i rfl
    change I = _ at ht
    have hb : I.1.2.1 = A.block u.2.1 := f.block i
    rw [← hb, ht, ← c.seat]
  have len (j s) : border U (A.labels t u.1 u.2.1 j) 0 (A.outer s) = U.borderLen t (J j s) :=
    border_eq U t (J j s)
  have any : ∃ j s, 0 < border U (A.labels t u.1 u.2.1 j) 0 (A.outer s) :=
    ⟨_, _, by rw [len, hit]; exact (q.border_pos _).mpr ⟨i, rfl⟩⟩
  rw [Family.pick, dite_eq_left any]
  obtain ⟨s, hs⟩ := any.choose_spec
  rw [len] at hs
  obtain ⟨j, hj⟩ := (q.border_pos _).mp hs
  have eq := f.station hc j i (by rw [hj, f.parent i]; exact congrArg Prod.fst (A.child.apply_symm_apply _))
    (by rw [hj, f.block i])
  have h := congrArg (fun v : U.Vtx => (A.child v.1).2) eq
  rw [hj] at h
  simpa only [J, Equiv.apply_symm_apply] using h

end Unification.OmegaNetworks.Compression.Sphere.Payload
end

/-! # Transporting the payload after printing a concentrated diagram -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Payload
open Assembly Coloring Rounds

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {U : Assembly.Template F}
    {c e : ℕ} (A : Family S U.scheme c) (old : B e → B S.ℓ)
    (s : Plan) (T : ℕ) (L : ℝ) (z height : ℕ)

/-- Both tapes are present, with the exterior bits still on the source side. -/
structure Pending where
  out : Contraction.Publication (x := x) (y := y) U s T L z height
  G : Diagram F x y
  data : S.format.obj
  initial : S.Presentation data G
  dir : initial.Directed
  tape : (Fmt.rows S.m S.d S.h (.addr e)).obj
  read : ∀ v j, old ((tape v).2 j) = (data v).2 j
  fits : S.Fits data (2 ^ S.m + wd x + wd y) height
  center : Centered (initial.toOrdered dir)
  retains : Retains (initial.toOrdered dir) out.showing.pres A.child A.outer

abbrev sourcePort (S : Scheme F) (U : Assembly.Template F) (e : ℕ) := (Fmt.rows S.m S.d S.h (.addr e)).pair U.format

def pending : Snapshot.{1} F x y where
  state := Pending (x := x) (y := y) A old s T L z height
  eval i := i.out.Q.diagram.eval
  port := (sourcePort S U e).pair (Fmt.payload S.m (2 ^ S.m + wd x + wd y) height)
  encode i a b := ((i.tape, i.out.r), S.store _ i.fits ((i.initial.toOrdered i.dir).exterior a b))

end Unification.OmegaNetworks.Compression.Sphere.Payload
end

/-! # Source and destination rows for exterior payload shipment -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Payload.Family
open Assembly Coloring
open scoped Classical
variable {F : Type} {S U : Scheme F} {z : ℕ} (A : Family S U z)

/-- Sort by block, destination span (zero on the source side),
then original span. All original exterior bits belong to seat zero. -/
abbrev depth (_ : Family S U z) := S.h + (U.e + S.e)

def positions : B A.depth ≃ B S.h × B U.e × B S.e :=
  (Match.rowIndex S.h (U.e + S.e)).trans ((Equiv.refl _).prodCongr (Match.rowIndex U.e S.e))

def rank (b : B S.h) (a : B U.e) (s : B S.e) := A.positions.symm (b, a, s)
def left (s : S.Span) := A.rank s.1.2.1 0 s.2
def right (r : S.format.obj) (s : S.Span) := A.rank s.1.2.1 (A.outer (S.direction r s)) s.2

def line (v : B S.m) (i : B A.depth) : S.Span := ((v, (A.positions i).1, 0), (A.positions i).2.2)

def put (w x : ℕ) : B w := ⟨x % 2 ^ w, Nat.mod_lt _ (by positivity)⟩

abbrev Question (e : ℕ) := Format.pair (.addr e) (.pair (.vec z (.addr U.ℓ)) (.pair (.addr A.depth) (.pair .bit (.addr z))))
abbrev Reply (w : ℕ) := SpanPlan.header w z A.depth

def respond (w : ℕ) {e : ℕ} (old : B e → B S.ℓ) (v : (A.Question e).obj) : (A.Reply w).obj :=
  let i := A.positions v.2.2.1
  let j := A.pick v.2.1
  let l := old v.1
  let size := put w (border S l 0 i.2.2)
  let key := A.rank i.1 0 i.2.2
  if v.2.2.2.1 then
    if v.2.2.2.2 = j ∧ i.2.1 = A.outer ((S.decode l).direction 0 i.2.2) then (0, size, key) else (0, 0, 0)
  else if i.2.1 = 0 then (j, size, key) else (0, 0, 0)

variable (r : S.format.obj) (t : U.format.obj) (w : ℕ)

def channel (s : S.Span) := A.pick (A.labels t s.1.1 s.1.2.1)
def send : SpanPlan.Entries S.m w z A.depth := fun v i =>
  let s := A.line v i
  if (A.positions i).2.1 = 0 then (A.channel t s, put w (S.borderLen r s), A.left s) else (0, 0, 0)
def take : SpanPlan.Entries U.m w z A.depth := fun v i =>
  let s := A.line (A.child v).1 i
  if (A.child v).2 = A.channel t s ∧ (A.positions i).2.1 = A.outer (S.direction r s)
    then (0, put w (S.borderLen r s), A.left s) else (0, 0, 0)

theorem line_rank (s : S.Span) (a : B U.e) (h : s.1.2.2 = 0) :
    A.line s.1.1 (A.rank s.1.2.1 a s.2) = s := by
  simp only [line, rank, Equiv.apply_symm_apply, ←h]

theorem send_at (s : S.Span) (hs : s.1.2.2 = 0) :
    A.send r t w s.1.1 (A.left s) = (A.channel t s, put w (S.borderLen r s), A.left s) := by
  unfold send
  rw [show A.line s.1.1 (A.left s) = s from A.line_rank s 0 hs]
  simp only [left, rank, Equiv.apply_symm_apply, ↓reduceIte]

theorem take_at (s : S.Span) (hs : s.1.2.2 = 0) :
    A.take r t w (A.shift r t s).1.1 (A.right r s) = (0, put w (S.borderLen r s), A.left s) := by
  have he : A.child (A.shift r t s).1.1 = (s.1.1, A.channel t s) := A.child.apply_symm_apply _
  unfold take
  rw [he, show A.line s.1.1 (A.right r s) = s from A.line_rank s _ hs]
  simp only [right, rank, Equiv.apply_symm_apply, and_self, ↓reduceIte]

theorem put_pos {w n : ℕ} (h : 0 < (put w n).val) : 0 < n :=
  h.trans_le (Nat.mod_le ..)

theorem send_cover (v : B S.m) (i : B A.depth) (hi : 0 < (A.send r t w v i).2.1.val) :
    ∃ s, 0 < S.borderLen r s ∧ s.1.1 = v ∧ A.left s = i := by
  dsimp only [send] at hi
  split_ifs at hi with hp
  · refine ⟨_, put_pos hi, rfl, ?_⟩
    apply A.positions.injective
    simp only [left, line, rank, Equiv.apply_symm_apply, ←hp]
  · exact (Nat.lt_irrefl _ hi).elim

theorem take_cover (v : B U.m) (i : B A.depth) (hi : 0 < (A.take r t w v i).2.1.val) :
    ∃ s, 0 < S.borderLen r s ∧ (A.shift r t s).1.1 = v ∧ A.right r s = i := by
  dsimp only [take] at hi
  split_ifs at hi with hp
  · let s := A.line (A.child v).1 i
    refine ⟨s, put_pos hi, ?_, ?_⟩
    · change A.child.symm ((A.child v).1, A.channel t s) = v
      rw [←hp.1, Equiv.symm_apply_apply]
    · apply A.positions.injective
      simp only [right, rank, Equiv.apply_symm_apply]
      rw [←hp.2]
      rfl
  · exact (Nat.lt_irrefl _ hi).elim

end Unification.OmegaNetworks.Compression.Sphere.Payload.Family
end

/-! # Compatibility of the two shipment orders -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Payload
open Assembly Coloring
open scoped Classical
variable {F : Type} {S U : Scheme F} {r : S.format.obj} {t : U.format.obj}
  {z : ℕ} (A : Family S U z)

private theorem span_lt (i j : S.Span) :
    S.spanOrd i < S.spanOrd j ↔
      i.1.2.1 < j.1.2.1 ∨ i.1.2.1 = j.1.2.1 ∧
        (i.1.2.2 < j.1.2.2 ∨ i.1.2.2 = j.1.2.2 ∧ i.2 < j.2) := by
  simp [Scheme.spanOrd, Scheme.row, Scheme.rowIndex_lt]

namespace Family
theorem rank_lt (a b : B S.h) (u v : B U.e) (i j : B S.e) :
    A.rank a u i < A.rank b v j ↔ a < b ∨ a = b ∧ (u < v ∨ u = v ∧ i < j) := by
  unfold rank positions
  simp [Scheme.rowIndex_lt]

theorem ordered (i j : S.Span) (hi : i.1.2.2 = 0) (hj : j.1.2.2 = 0) (h : S.spanOrd i < S.spanOrd j) :
    A.left i < A.left j := by
  rw [span_lt, hi, hj] at h
  simpa [left, rank_lt] using h

theorem route (i : S.Span) : A.child (A.shift r t i).1.1 = (i.1.1, A.channel t i) :=
  A.child.apply_symm_apply _

theorem merged (i j : S.Span) (hi : i.1.2.2 = 0) (hj : j.1.2.2 = 0)
    (hs : (A.shift r t i).1.1 = (A.shift r t j).1.1) (hr : A.right r i < A.right r j) :
    U.spanOrd (A.shift r t i) < U.spanOrd (A.shift r t j) ∨
      (A.shift r t i = A.shift r t j ∧ S.skip r i + S.borderLen r i ≤ S.skip r j) := by
  rw [right, right, rank_lt] at hr
  rcases hr with hb|⟨hb, hd|⟨hd, hlt⟩⟩
  · exact .inl ((span_lt ..).mpr (.inl hb))
  · exact .inl ((span_lt ..).mpr (.inr ⟨congrArg A.block hb, .inr ⟨rfl, hd⟩⟩))
  · have hh := congrArg (fun a => (A.child a).1) hs
    simp only [route] at hh
    have hv : i.1 = j.1 := Prod.ext hh (Prod.ext hb (hi.trans hj.symm))
    exact .inr ⟨Prod.ext (Prod.ext hs (Prod.ext (congrArg A.block hb) rfl)) hd,
      S.skip_gap r hv (A.outer.injective hd) hlt⟩

end Family
variable [Field F] {x y : Wire} {G H : Diagram F x y} {p : S.Presentation r G}
  {q : U.Presentation t H} (hc : Centered p)

include hc in
theorem Centered.seat (i : S.Span) (hi : 0 < S.borderLen r i) : i.1.2.2 = 0 := by
  obtain ⟨k, rfl⟩ := (p.border_pos _).mp hi
  rw [owner]
  exact hc _

theorem Family.spec {V k w : ℕ} (hf : S.Fits r V k) (hw : k < w)
    (hb : ∀ i, let a := (p.boundary i).val; let b := (q.boundary i).val
      b.1 = A.shift r t a.1 ∧ b.2.val = S.skip r a.1 + a.2.val)
    (hc : Centered p) :
    SpanPlan.Spec p q A.child (A.shift r t) (S.skip r) A.left (A.right r) (A.send r t w) (A.take r t w) := by
  have he (i : S.Span) : (Family.put w (S.borderLen r i)).val = S.borderLen r i :=
    Nat.mod_eq_of_lt (((S.border_le ..).trans (hf.2 _)).trans_lt (Nat.pow_lt_pow_right (by decide) hw))
  refine ⟨fun i _ => congrArg Prod.fst (A.route i), hb, fun i j hi hj _ => A.ordered i j (hc.seat i hi) (hc.seat j hj),
    fun i j hi hj => A.merged i j (hc.seat i hi) (hc.seat j hj), ?_, ?_, A.send_cover r t w, A.take_cover r t w⟩
  · intro i hi
    rw [A.send_at _ _ _ i (hc.seat i hi), A.route]
    exact ⟨rfl, he i, rfl⟩
  · intro i hi
    rw [A.take_at _ _ _ i (hc.seat i hi)]
    exact ⟨rfl, he i, rfl⟩

end Unification.OmegaNetworks.Compression.Sphere.Payload
end

/-!
# One shared dictionary gate to issue all shipment instructions

The first input label encodes a terminal wave record and still
contains its original header. The other labels belong to the
children of the same host, in the same block.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Payload.Family
open Assembly Coloring
open scoped Classical
variable {F : Type} {S U : Scheme F} {z e : ℕ} (A : Family S U z) (w : ℕ)
  (old : B e → B S.ℓ)

abbrev StageRows (_ : Family S U z) (e : ℕ) := Fmt.rows S.m S.d S.h (.addr e)
abbrev Data (e : ℕ) := (A.StageRows e).pair U.format

def peer (i : B (S.m + z)) : B (U.m + z) :=
  (Match.rowIndex U.m z).symm (A.child.symm (Match.rowIndex S.m z i), 0)

abbrev Script := Assembly.Payload.Script S.m U.m z w A.depth

def script (r : S.format.obj) (t : U.format.obj) : (A.Script w).obj :=
  SpanPlan.emit A.peer (A.send r t w, A.take r t w)

def ask (x : (A.Data e).obj) (v : B S.m) (i : B A.depth) (b : Bool) (c : B z) :
    (A.Question e).obj :=
  ((x.1 v).2 (A.positions i).1, A.labels x.2 v (A.positions i).1, i, b, c)

abbrev Grid (C : Format) := SpanPlan.Ports S.m U.m (.vec A.depth C) (.vec A.depth C)
abbrev Jobs (e : ℕ) := A.Grid (A.Question e)
abbrev Results := A.Grid (A.Reply w)

def jobs (x : (A.Data e).obj) : (A.Jobs e).obj :=
  (fun v i => A.ask x v i false 0, fun v i => A.ask x (A.child v).1 i true (A.child v).2)

def answers (x : (A.Jobs e).obj) : (A.Results w).obj :=
  (fun v i => A.respond w old (x.1 v i), fun v i => A.respond w old (x.2 v i))

def issue : (A.Data e).obj → (A.Script w).obj := SpanPlan.emit A.peer ∘ A.answers w old ∘ A.jobs

theorem issue_eq (r : S.format.obj) (x : (A.Data e).obj) (hr : ∀ v j, old ((x.1 v).2 j) = (r v).2 j) :
    A.issue w old x = A.script w r x.2 := by
  have hf (v : B S.m) (i : B A.depth) :
      border S ((r v).2 (A.positions i).1) 0 (A.positions i).2.2 = S.borderLen r (A.line v i) :=
    border_eq S r (A.line v i)
  unfold issue script Function.comp
  apply congrArg (SpanPlan.emit A.peer)
  refine Prod.ext ?_ ?_ <;> funext v i
  · simp only [answers, jobs, ask, respond, Bool.false_eq_true, ↓reduceIte, hr, hf]
    rfl
  · simp only [answers, jobs, ask, respond, ↓reduceIte, hr, hf]
    rfl

private theorem bit_ask (v : B S.m) (i : B A.depth) (b : Bool) (c : B z) (j : (A.Question e).pins) :
    (∃ l, ∀ x, (A.Question e).code (A.ask x v i b c) j = (A.Data e).code x l) ∨
    ∃ u, ∀ x, (A.Question e).code (A.ask x v i b c) j = u := by
  rcases j with j | ⟨k, j⟩ | j
  · exact .inl ⟨.inl (v, .inr ((A.positions i).1, j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (A.child.symm (v, k), .inr (A.block (A.positions i).1, j)), fun _ => rfl⟩
  · exact .inr ⟨((Format.addr A.depth).pair (.pair .bit (.addr z))).code (i, b, c) j, fun _ => rfl⟩

variable [Field F]

private theorem jobs_net : Circuit F (A.Data e) (A.Jobs e) A.jobs ((A.Data e).width + 34 * (A.Jobs e).width) := by
  apply Window.Tile.project_const
  rintro (⟨v, i, j⟩|⟨v, i, j⟩)
  · exact A.bit_ask v i false 0 j
  · exact A.bit_ask (A.child v).1 i true (A.child v).2 j

def gate : Table F := weightTable (A.respond w old) (fun _ => 1)
def arity (e : ℕ) := (A.Question e).width + (A.Reply w).width

def issueCost (e : ℕ) :=
  4 * ((A.Data e).width + 34 * (A.Jobs e).width) + (2 ^ S.m + 2 ^ U.m) * (2 ^ A.depth * (1 + A.arity w e)) +
    4 * SpanPlan.emitCost S.m U.m w z A.depth

theorem program {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (ha : A.arity w e ≤ u) (ht : A.gate w old ∈ L) :
    Map F u L (A.Data e) (A.Script w) (A.issue w old) (A.issueCost w e) := by
  have one : Map F u L (A.Question e) (A.Reply w) (A.respond w old) (1 + A.arity w e) := by
    rw [arity, ←add_assoc]
    exact Kernel.lookup ha ht
  have many (m : ℕ) := Map.vec _ fun _ : B m => Map.vec _ fun _ : B A.depth => one
  unfold issueCost
  rw [add_mul (2 ^ S.m)]
  exact ((Map.circuit hu A.jobs_net).comp ((many S.m).par (many U.m))).comp (Map.circuit hu (SpanPlan.emit_net A.peer F))

end Unification.OmegaNetworks.Compression.Sphere.Payload.Family
end

/-! # Retaining the printed template while issuing transfer instructions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Payload
open Assembly Coloring Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {U : Assembly.Template F}
    {c e : ℕ} (A : Family S U.scheme c) (old : B e → B S.ℓ)
    (s : Plan) (T : ℕ) (L : ℝ) (z height : ℕ)

local notation "W" => height + 1
local notation "X" => sourcePort S U e
local notation "J" => Pending (x := x) (y := y) A old s T L z height

def controlCost (e : ℕ) := 28 * (sourcePort S U e).width + 8 * U.format.width +
  8 * (A.Data e).width + A.issueCost W e

theorem commands {u : ℕ} {labels : Set (Table F)} (hu : 3 ≤ u) (ha : A.arity W e ≤ u)
    (ht : A.gate W old ∈ labels) :
    Computes F u labels X (U.format.pair (A.Script W)) (fun i : J => (i.tape, i.out.r))
      (fun i => (i.out.r, A.script W i.data i.out.r.1)) (fun _ => 1) (controlCost A height e) := by
  let y (i : J) : (X).obj := (i.tape, i.out.r)
  let pr : (X).obj → (A.Data e).obj := fun i => (i.1, i.2.1)
  have keep : Circuit F X U.format Prod.snd ((X).width + 2 * U.format.width) :=
    Circuit.project Sum.inr (fun _ _ => rfl)
  have pick : Circuit F X (A.Data e) pr ((X).width + 2 * (A.Data e).width) :=
    Circuit.project (Sum.map id Sum.inl) (by rintro _ (i|j) <;> rfl)
  have hold := Computes.of_map (L := labels) (x := y) (y := fun i => i.out.r) (Map.circuit hu keep)
    (fun _ => rfl)
  have send := Computes.of_map (x := y) (y := fun i => A.script W i.data i.out.r.1)
    ((Map.circuit hu pick).comp (A.program W old hu ha ht))
    (fun i => A.issue_eq W old i.data (pr (y i)) i.read)
  have h := hold.pair hu send
  simp only [one_mul] at h
  exact h.mono (by unfold controlCost; omega)

end Unification.OmegaNetworks.Compression.Sphere.Payload
end

/-! # Widths of the shipment instructions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Payload.Family
open Assembly Coloring
open Surface.Local (Rates)
variable {F : Type} {S U : Scheme F} {c : ℕ} (A : Family S U c) (w e : ℕ)

include A in
theorem dimensions : 2 ^ U.m = 2 ^ S.m * 2 ^ c := by
  simpa only [B, Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr A.child

include A in
theorem host : U.m = S.m + c := by
  have h := A.dimensions
  rw [← pow_add] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) h

theorem questionWidth : (A.Question e).width = e + 2 ^ c * U.ℓ + A.depth + 1 + c := by
  simp only [Question, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]
  ring

theorem width : A.arity w e = e + 2 ^ c * U.ℓ + 2 * A.depth + 1 + 2 * c + w := by
  rw [arity, questionWidth]
  simp only [Reply, SpanPlan.header, Format.width_pair, Format.width_addr]
  ring

theorem jobWidth : (A.Jobs e).width = (2 ^ S.m + 2 ^ U.m) * (2 ^ A.depth * (A.Question e).width) := by
  rw [Jobs, Grid, SpanPlan.Ports, Format.width_pair, Format.width_vec, Format.width_vec, Format.width_vec, Format.width_vec]
  ring

end Unification.OmegaNetworks.Compression.Sphere.Payload.Family
end

/-! # Every exterior bit arrives at its prescribed position -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Payload
open Assembly Coloring Packing
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {G H : Diagram F x y}
  {S U : Scheme F} {r : S.format.obj} {t : U.format.obj}
  {p : S.Presentation r G} {q : U.Presentation t H} {z : ℕ}
  {A : Family S U z} {h : p.Directed}

local notation "P" => p.toOrdered h
local notation "D" => p.ordered h

private theorem offset {v : (D).V} {w : H.V} (c : Carrier P q A.child A.outer v w)
    (i : slots x ⊕ slots y) (hi : portEnd D i = v) :
    S.direction r ((P).boundary i).val.1 = i.isRight ∧
    (q.boundary i).val.2.val = S.skip r ((P).boundary i).val.1 + ((P).boundary i).val.2.val := by
  cases i with
  | inl i =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (((D).mem_extLeft v i).mpr hi)
    exact ⟨(p.skipLeft h v j).2.1, (c.left j).2.trans (p.skipLeft h v j).2.2⟩
  | inr i =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (((D).mem_extRight v i).mpr hi)
    exact ⟨(p.skipRight h v j).2.1, (c.right j).2.trans (p.skipRight h v j).2.2⟩

private theorem captured (f : Retains p q A.child A.outer) (hc : Centered p) (i : slots x ⊕ slots y)
    (hd : S.direction r (p.boundary i).val.1 = i.isRight) :
    (q.boundary i).val.1 = A.shift r t (p.boundary i).val.1 := by
  obtain ⟨w, c⟩ := f i
  have hb := Retains.block (A := A) f i
  have hu := Retains.channel (A := A) f hc i
  have hv : (q.boundary i).val.1.1.1 = (A.shift r t (p.boundary i).val.1).1.1 := by
    apply A.child.injective
    rw [A.route]
    exact Prod.ext (f.parent i) hu.symm
  have hz : (q.boundary i).val.1.1.2.2 = 0 := by rw [c.owns i rfl]; exact c.seat
  have hs : (q.boundary i).val.1.2 = A.outer (S.direction r (p.boundary i).val.1) := by
    rw [hd, c.owns i rfl]
  exact Prod.ext (Prod.ext hv (Prod.ext hb hz)) hs

variable (f : Retains (p.toOrdered h) q A.child A.outer) (hc : Centered (p.toOrdered h))
include f hc

theorem Retains.bits (i : slots x ⊕ slots y) :
    let a := ((P).boundary i).val
    let b := (q.boundary i).val
    b.1 = A.shift r t a.1 ∧ b.2.val = S.skip r a.1 + a.2.val := by
  obtain ⟨w, c⟩ := f i
  have he := offset (p := p) (h := h) (q := q) (A := A) c i rfl
  exact ⟨captured (p := P) (q := q) (A := A) f hc i he.1, he.2⟩

theorem Retains.supplies {V V' k w : ℕ} (hx : S.Fits r V k) (hy : U.Fits t V' k) (hw : k < w) :
    (P).Supplies q hx hy (A.script w r t) :=
  by
    have t := A.spec (p := p.toOrdered h) (q := q) hx hw (Retains.bits (p := p) (q := q) (h := h) (A := A) f hc) hc
    exact t.supplies hx hy hw hw

end Unification.OmegaNetworks.Compression.Sphere.Payload
end

/-! # Completing the concentration step with its exterior assignments -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Payload
open Assembly Coloring Rounds

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {U : Assembly.Template F}
    {c e : ℕ} (A : Family S U.scheme c) (old : B e → B S.ℓ)
    (s : Plan) (T : ℕ) (L : ℝ) (z height : ℕ) (q : Contraction.Prices F)

local notation "m" => S.m
local notation "m'" => U.scheme.m
local notation "W" => height + 1
local notation "J" => Pending (x := x) (y := y) A old s T L z height

def price (e N : ℕ) :=
  controlCost A height e + q.shipment U.format.width m (2 ^ m + N) height m' (2 ^ m' + N) height c W A.depth

private theorem room (h : m ≤ m') (hw : m' + c + height + 2 ≤ q.w) :
    2 ^ c * ((max height height + 1) * (2 ^ m + 2 ^ m')) < 2 ^ q.w := by
  rw [max_self]
  have hp : height + 1 ≤ 2 ^ height := Nat.lt_two_pow_self
  calc
    _ ≤ 2 ^ c * (2 ^ height * (2 ^ m' + 2 ^ m')) := by gcongr
    _ = 2 ^ (c + height + (m' + 1)) := by rw [pow_add, pow_add, pow_succ]; ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem transfer {u : ℕ} {labels : Set (Table F)} (hu : 3 ≤ u) (ha : A.arity W e ≤ u)
    (ht : A.gate W old ∈ labels) (hm : 1 ≤ m) (hn : m ≤ m') (hw : m' + c + height + 2 ≤ q.w) :
    Transforms F u labels (pending (x := x) (y := y) A old s T L z height)
      (Contraction.publication U s T L z height) (price A height q e (wd x + wd y)) := by
  let X := J × Val x × Val y
  let src (i : X) := ((pending A old s T L z height).encode i.1 i.2.1 i.2.2).2
  let dst (i : X) := ((Contraction.publication U s T L z height).encode i.1.out i.2.1 i.2.2).2
  have ok (i : J) : (i.initial.toOrdered i.dir).Supplies i.out.showing.pres i.fits i.out.fits
      (A.script W i.data i.out.r.1) :=
    Retains.supplies (p := i.initial) (h := i.dir) (A := A) i.retains i.center i.fits i.out.fits (Nat.lt_succ_self _)
  have h := commands (x := x) (y := y) A old s T L z height hu ha ht
  have run := q.ship (f := src) (g := dst) hu hm (hm.trans hn) (room height q hn hw)
    (h.restrict (fun i : X => i.1)) (fun i v => (ok i.1).carries _ _ v)
  unfold price
  rw [← add_assoc (2 ^ m), ← add_assoc (2 ^ m')]
  exact Transforms.deterministic (fun i => i.out) (fun _ => rfl) run

end Unification.OmegaNetworks.Compression.Sphere.Payload
end

/-!
# Bounds for the uniformly controlled local expansion

The constants are chosen before the scale, the working field and
the input layer. The output labels grow at most linearly in the
grouped label width and the logarithms of the scale and field size.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.SphereScale
open Assembly
variable {F : Type} [Field F]

def portBase (S : Scheme F) (q : Contraction.Prices F) (height : ℕ) :=
  1000 + S.h + S.e + height + q.W

def rowBase (S : Scheme F) (q : Contraction.Prices F) (height f : ℕ) :=
  portBase S q height + 2 ^ S.e + S.ℓ + f

def hostBase (S : Scheme F) (q : Contraction.Prices F) (height f : ℕ) :=
  rowBase S q height f + S.m + q.w + q.w ^ q.power

def fullCost (S : Scheme F) (q : Contraction.Prices F) (height f N J : ℕ) :=
  2 ^ S.m * (hostBase S q height f) ^ J + 2 ^ (S.m + S.h) * (rowBase S q height f) ^ J +
    N * (portBase S q height) ^ J

def fullArity (S : Scheme F) (height f J : ℕ) := J * (1 + S.ℓ + S.e + S.h + height + f)

def Controlled (K : Type) [Field K] (s : Plan) (p l b A J : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra K F] [ExpChar F p]
    (T d f z : ℕ), Scales ((4 * 5) ^ 300) 10 s.D T (p ^ l) b d → Ready K 10 s.D ((4 * 5) ^ 300) (p ^ l) b d →
    A * (1 + T) ^ A ≤ Fintype.card F → T ≤ 2 ^ f → Fintype.card F ≤ 2 ^ f →
    0 < s.b * z → (s.b * z) * s.D ^ s.C ≤ T → T ≤ (s.b * z) * s.M →
    ∀ (x y : Wire) (P : Layer F x y) (a : ℕ) (θ L : ℝ) (B : P.template.Binning a s.D T (d * b) θ)
      (t : ∀ i, B.Trial (P.presents i) L) (q : Contraction.Prices F),
      (∀ i, Nonempty (P.board i).V) → P.template.scheme.d ≤ 4 → B.target.m + P.height + J ≤ q.w →
      ∃ (U : Assembly.Template F) (labels : Finset (Table F)),
        U.scheme.h = a ∧ B.target.m ≤ U.scheme.m ∧ U.scheme.m ≤ B.target.m + J ∧ U.scheme.k = 0 ∧
        U.scheme.d ≤ J ∧ 2 ^ U.scheme.e ≤ J ∧ U.scheme.ℓ + U.count ≤ J * (B.target.ℓ + 1 + f) ∧ labels.card ≤ J ∧
        Transforms F (fullArity B.target P.height f J) (↑labels)
          (P.masked B t (Layer.panelRadius s.D)) (Contraction.publication U s T L z P.height)
          (fullCost B.target q P.height f (wd x + wd y) J)

end Unification.OmegaNetworks.Compression.Rounds.SphereScale
end

/-! # From grouped labels to the terminal motion records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Layer

open Assembly Coloring Sphere.Surface.Local SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F] {x y : Wire}
    {a D T b d ℓ p l : ℕ} [ExpChar F p] {θ L : ℝ}
    (P : Layer F x y) (B : P.template.Binning a D T (d * b) θ)
    (t : ∀ i, B.Trial (P.presents i) L)

local notation "g" => ((4 * 5) ^ 300 : ℕ)
local notation "Cfg" => Input.design B.target g ℓ D b d p l
variable (sc : Scales g ℓ D T (p ^ l) b d) (hK : SphereScale.Ready K ℓ D g (p ^ l) b d)
    (hF : room ℓ D g *(2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F) (k : ℕ)

variable {k} (q : Contraction.Prices F) {u : ℕ} {labels : Set (Table F)}

omit [Fintype F] [ExpChar F p] in
private theorem pricesEq (S : Scheme F) (n i j r t p l k : ℕ) (Z : Format) :
    let C := Input.design S n i j r t p l
    let v := C.entryCap S.ℓ k
    2 ^ S.h * (Boot.own S.d (panelRadius j) (horizon (j ^ 5) C.waves 0) S.ℓ k).width ≤ v ∧
      Boot.cost S.m S.d S.h (panelRadius j) (horizon (j ^ 5) C.waves 0) S.ℓ k v (q.fee (S.m + S.d) v) Z +
        C.price q (Input.panelQuery S n i j r t p l k).width k Z ≤ C.work q S.ℓ k Z :=
  ⟨le_rfl, le_rfl⟩

theorem moveLayer (ha : initialChoices ℓ D b d ≤ 2 ^ k)
    (hk : Frame.budget F (Cfg).chart (Cfg).g (Cfg).H (Cfg).M (Cfg).D (Cfg).U ≤ 2 ^ k)
    (hw : B.target.m + (Cfg).hops ≤ q.w) (hu : (Cfg).arity B.target.ℓ k ≤ u)
    (ht : ↑(P.motionCalls B sc hK hF k) ⊆ labels) :
    Transforms F u labels (P.masked B t (panelRadius D)) (P.moved B t sc hK hF k)
      ((Cfg).work q B.target.ℓ k (P.panelPort B)) := by
  have small : 3 ≤ u := (Nat.le_add_right ..).trans hu
  have hm : 1 ≤ B.target.m + B.target.d := by
    change 1 ≤ P.template.scheme.m + (P.template.scheme.h - a + 1) + _
    omega
  have hd : B.target.d ≤ (Cfg).hops := (Cfg).degree_le_hops
  have tag := q.access (L := labels) small hm ((Nat.add_le_add_left hd _).trans hw)
    ((Cfg).entryCap B.target.ℓ k)
  have fits : 2 * (Input.panelQuery B.target g ℓ D b d p l k).width ≤ u := by
    rw [panelWidth_eq]
    exact ((Cfg).entry_fits _ _).trans hu
  have he := pricesEq q B.target g ℓ D b d p l k (P.panelPort B)
  have h₀ := P.installPanel B t sc hK ha small tag he.1 fits (ht (Finset.mem_insert_self ..))
  have h₁ := P.movePanel B t sc hK hF q hk hw hu ht
  exact (h₀.comp h₁).mono he.2

end Unification.OmegaNetworks.Compression.Rounds.Layer
end

/-!
# Cost of shipping the payload through concentration

Factor out the number of hosts and blocks before bounding the
coefficients. Only the exterior-bit term uses the port base.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Payload
open Assembly Rounds Coloring BatchDescent.Phase

namespace Price

structure Input (J : ℕ) where
  F : Type
  [field : Field F]
  S : Scheme F
  U : Assembly.Template F
  c : ℕ
  e : ℕ
  f : ℕ
  k : ℕ
  A : Family S U.scheme c
  q : Contraction.Prices F
  src : 2 ^ S.d ≤ J
  dst : 2 ^ U.scheme.d ≤ J
  fan : 2 ^ c ≤ J
  spans : 2 ^ U.scheme.e ≤ J
  labels : U.scheme.ℓ + U.count + e ≤ J * (1 + S.ℓ + f)

attribute [instance] Input.field

namespace Input
variable {J : ℕ} (i : Input J)
abbrev w := i.k + 1
abbrev d := i.A.depth
abbrev links := 2 ^ i.c
abbrev hosts := 1 + i.links
abbrev slots := 2 ^ (i.U.scheme.e + i.S.e)
abbrev bits := 1000 + i.q.W + i.k + i.k
abbrev short := i.bits + i.c + i.w + i.d
abbrev long := i.short + i.S.m + i.U.scheme.m + i.q.w + i.q.w ^ i.q.power

def hostCharge (K : ℕ) :=
  40 * (2 ^ i.S.d * i.S.m) + 52 * i.links * (2 ^ i.U.scheme.d * (i.U.scheme.m + 2) + 2) +
    4 * (i.hosts * 35 * (i.w + i.links * i.w) + 34 * i.links * (i.U.scheme.m + i.c)) +
    i.hosts * i.links * i.long ^ K + i.hosts * i.bits ^ K

def rowCharge (K : ℕ) :=
  40 * i.e + 52 * i.links * (i.U.scheme.ℓ + i.U.count) +
    i.hosts * i.slots * (136 * (i.A.Question i.e).width + 1 + i.A.arity i.w i.e+
      4 * (i.links * (100 + (2 * i.d + i.c + i.w)) ^ 140 + 35 * (i.c + 3 * i.w)) + i.links * i.short ^ K)

private theorem format_bound : i.U.scheme.format.width ≤ i.U.format.width := by
  rw [Assembly.Template.format, Format.width_pair]
  exact Nat.le_add_right ..

theorem price_split : ∃ K : ℕ, ∀ (J : ℕ) (i : Input J) (N : ℕ),
    price i.A i.k i.q i.e N ≤ 2 ^ i.S.m * i.hostCharge K +
      2 ^ (i.S.m + i.S.h) * i.rowCharge K + N * (2 * i.bits ^ K) := by
  obtain ⟨K, h⟩ := Contraction.Prices.shipment_le
  refine ⟨K, fun J i N => ?_⟩
  have h₁ := h i.F i.q i.U.format.width i.S.m (2 ^ i.S.m + N) i.k
    i.U.scheme.m (2 ^ i.U.scheme.m + N) i.k i.c i.w i.d
  have h₂ : (i.A.Data i.e).width ≤ (sourcePort i.S i.U i.e).width := by
    rw [Family.Data, sourcePort, Format.width_pair, Format.width_pair]
    exact Nat.add_le_add_left i.format_bound _
  have h₃ : controlCost i.A i.k i.e ≤
      40 * (sourcePort i.S i.U i.e).width + 8 * i.U.format.width + 136 * (i.A.Jobs i.e).width+
      (2 ^ i.S.m + 2 ^ i.U.scheme.m) * (2 ^ i.d * (1 + i.A.arity i.w i.e))+
      4 * SpanPlan.emitCost i.S.m i.U.scheme.m i.w i.c i.d := by
    unfold controlCost Family.issueCost w d
    omega
  refine (Nat.add_le_add h₃ h₁).trans_eq ?_
  unfold hostCharge rowCharge
  rw [sourcePort, Format.width_pair, Fmt.width_rows, Format.width_addr, Assembly.Template.width,
    i.A.jobWidth, SpanPlan.emit_price]
  simp only [w, d, short, long, bits, hosts, links, slots, Family.depth, ← i.A.height, pow_add, i.A.dimensions]
  generalize (100 + (2 * (i.S.h + (i.U.scheme.e + i.S.e)) + i.c + (i.k + 1))) ^ 140 = a
  ring

abbrev port := SphereScale.portBase i.S i.q i.k
abbrev row := SphereScale.rowBase i.S i.q i.k i.f
abbrev host := SphereScale.hostBase i.S i.q i.k i.f

theorem port_two : 2 ≤ i.port := by unfold port SphereScale.portBase; omega
theorem port_row : i.port ≤ i.row := le_trans (le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)) (Nat.le_add_right ..)
theorem row_host : i.row ≤ i.host := by unfold row host SphereScale.hostBase; omega
theorem row_two : 2 ≤ i.row := i.port_two.trans i.port_row
theorem host_two : 2 ≤ i.host := i.row_two.trans i.row_host

end Input
variable {J : ℕ}
local notation "I" => Input J
local notation "Port" => Poly (Input.port (J := J))
local notation "Row" => Poly (Input.row (J := J))
local notation "Host" => Poly (Input.host (J := J))

private theorem bits : Port (fun i => i.bits) :=
  ((Poly.const Input.port_two 2).mul (Poly.of_le Input.port_two (fun _ => le_rfl))).mono
    (fun i => by unfold Input.bits Input.port SphereScale.portBase; omega)

private theorem row_num (a : ℕ) : Row (fun _ => a) := Poly.const Input.row_two a
private theorem host_num (a : ℕ) : Host (fun _ => a) := Poly.const Input.host_two a

private theorem fan : Row (fun i => 2 ^ i.c) := (row_num J).mono Input.fan
private theorem spans : Row (fun i => 2 ^ i.U.scheme.e) := (row_num J).mono Input.spans

private theorem old : Row (fun i => 2 ^ i.S.e) :=
  Poly.of_le Input.row_two (fun i => by unfold Input.row SphereScale.rowBase; omega)

private theorem labels : Row (fun i => i.U.scheme.ℓ + i.U.count + i.e) := by
  refine ((row_num J).mul (Poly.of_le Input.row_two fun _ => le_rfl)).mono fun i => ?_
  refine i.labels.trans (Nat.mul_le_mul_left _ ?_)
  change _ ≤ i.port + 2 ^ i.S.e + i.S.ℓ + i.f
  have := i.port_two
  generalize 2 ^ i.S.e = n
  omega

private theorem depth : Row (fun i => i.d) := by
  have h : Port (fun i => i.S.h) := Poly.of_le Input.port_two
    (fun i => by unfold Input.port SphereScale.portBase; omega)
  exact (h.grow Input.port_row).add (spans.of_exp.add old.of_exp)

private theorem length : Row (fun i => i.w) := by
  have h : Port (fun i => i.w) := Poly.of_le Input.port_two
    (fun i => by unfold Input.w Input.port SphereScale.portBase; omega)
  exact h.grow Input.port_row

private theorem short : Row (fun i => i.short) :=
  (((bits.grow Input.port_row).add fan.of_exp).add length).add depth

private theorem rowCharge (K : ℕ) : Row (fun i => i.rowCharge K) := by
  have hl : Row (fun i => i.U.scheme.ℓ + i.U.count) := labels.mono (fun _ => Nat.le_add_right ..)
  have hd : Row (fun i => i.U.scheme.ℓ) := hl.mono (fun _ => Nat.le_add_right ..)
  have he : Row (fun i => i.e) := labels.mono (fun _ => Nat.le_add_left ..)
  have hh : Row (fun i => (i.A.Question i.e).width) :=
    ((((he.add (fan.mul hd)).add depth).add (row_num 1)).add fan.of_exp).mono
      (fun i => (i.A.questionWidth i.e).le)
  have ha : Row (fun i => i.A.arity i.w i.e) :=
    (((((he.add (fan.mul hd)).add ((row_num 2).mul depth)).add (row_num 1)).add
      ((row_num 2).mul fan.of_exp)).add length).mono (fun i => (i.A.width i.w i.e).le)
  have hpow := ((row_num (J := J) 100).add ((((row_num 2).mul depth).add fan.of_exp).add length)).pow 140
  have htail := (row_num 4).mul ((fan.mul hpow).add
    ((row_num 35).mul (fan.of_exp.add ((row_num 3).mul length))))
  have hctrl := ((((row_num 136).mul hh).add (row_num 1)).add ha).add htail
  have htotal := ((row_num (J := J) 1).add fan).mul (spans.exp_add old)
  exact (((row_num 40).mul he).add (((row_num 52).mul fan).mul hl)).add
    (htotal.mul (hctrl.add (fan.mul (short.pow K))))

private theorem hostCharge (K : ℕ) : Host (fun i => i.hostCharge K) := by
  have hm : Host (fun i => i.S.m) :=
    Poly.of_le Input.host_two (fun i => by unfold Input.host SphereScale.hostBase; omega)
  have hw : Host (fun i => i.q.w) :=
    Poly.of_le Input.host_two (fun i => by unfold Input.host SphereScale.hostBase; omega)
  have hv : Host (fun i => i.q.w ^ i.q.power) :=
    Poly.of_le Input.host_two (fun _ => Nat.le_add_left ..)
  have hL : Host (fun i => 2 ^ i.c) := fan.grow Input.row_host
  have hc := hL.of_exp
  have hH := (host_num 1).add hL
  have hM : Host (fun i => i.U.scheme.m) := (hm.add hc).mono (fun i => i.A.host.le)
  have hl : Host (fun i => i.long) := ((((short.grow Input.row_host).add hm).add hM).add hw).add hv
  have h₁ : Host (fun i => 2 ^ i.S.d) := (host_num J).mono Input.src
  have h₂ : Host (fun i => 2 ^ i.U.scheme.d) := (host_num J).mono Input.dst
  have hu := (host_num 40).mul (h₁.mul hm)
  have ht := ((host_num 52).mul hL).mul ((h₂.mul (hM.add (host_num 2))).add (host_num 2))
  have ha := (length (J := J)).grow Input.row_host
  have hd := ((hH.mul (host_num 35)).mul (ha.add (hL.mul ha))).add
    (((host_num 34).mul hL).mul (hM.add hc))
  exact (((hu.add ht).add ((host_num 4).mul hd)).add ((hH.mul hL).mul (hl.pow K))).add
    (hH.mul (((bits.grow Input.port_row).grow Input.row_host).pow K))

theorem uniform (J : ℕ) : ∃ k : ℕ, ∀ (i : Input J) (N : ℕ),
    price i.A i.k i.q i.e N ≤ SphereScale.fullCost i.S i.q i.k i.f N k := by
  obtain ⟨K, hK⟩ := Input.price_split
  obtain ⟨a, ha⟩ := (hostCharge (J := J) K).bound
  obtain ⟨b, hb⟩ := (rowCharge (J := J) K).bound
  obtain ⟨c, hc⟩ := ((Poly.const Input.port_two 2).mul ((bits (J := J)).pow K)).bound
  let n := max a (max b c)
  refine ⟨n, fun i N => (hK J i N).trans ?_⟩
  have inc {z k : ℕ} (hz : 2 ≤ z) (hk : k ≤ n) : z ^ k ≤ z ^ n :=
    Nat.pow_le_pow_right (by omega) hk
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ ((ha i).trans (inc i.host_two (le_max_left ..))))
    (Nat.mul_le_mul_left _ ((hb i).trans (inc i.row_two ((le_max_left ..).trans (le_max_right ..))))))
    (Nat.mul_le_mul_left _ ((hc i).trans (inc i.port_two ((le_max_right ..).trans (le_max_right ..)))))

end Price

/-- At bounded degree the same exponent works for every field and payload size. -/
theorem price_bound (J : ℕ) : ∃ K : ℕ, ∀ (F : Type) [Field F]
    (S : Scheme F) (U : Assembly.Template F) (c e f height N : ℕ)
    (A : Family S U.scheme c) (q : Contraction.Prices F),
    2 ^ S.d ≤ J → 2 ^ U.scheme.d ≤ J → 2 ^ c ≤ J → 2 ^ U.scheme.e ≤ J →
    U.scheme.ℓ + U.count + e ≤ J * (1 + S.ℓ + f) →
    price A height q e N ≤ SphereScale.fullCost S q height f N K := by
  obtain ⟨k, hk⟩ := Price.uniform J
  exact ⟨k, fun F _ S U c e f h N A q hd hd' hc he hl =>
    hk ⟨F, S, U, c, e, f, h, A, q, hd, hd', hc, he, hl⟩ N⟩

end Unification.OmegaNetworks.Compression.Sphere.Payload
end

/-! # Common majorants for the three scales of terminal work -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels
open Assembly Contraction

variable {δ : ℝ} {p : Design δ} {M : ℕ} (v : Levels p M) (s : Plan)
  {F : Type} [Field F] {x y : Wire} (W : Prices F)

def bitPrice := 1000 + W.W + 2 * (v.span + s.d + s.p)
def recordPrice (E : ℕ) := v.bitPrice s W + 8 + v.box (E + E)
def hostPrice (n E : ℕ) := v.recordPrice s W E + 4 * Nat.clog 2 n + W.w + W.w ^ W.power
def endCap (E : ℕ) := 3 + 32 * s.D * v.finalWidth + 64 * v.recordPrice s W E

def endCost (n m E e J : ℕ) :=
  ⌊((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) *
      ((v.hostPrice s W n E : ℝ) ^ J / (2 : ℝ) ^ v.remaining + (v.recordPrice s W E : ℝ) ^ J) +
    ((e : ℝ) + 256 * s.D / s.floor * v.finalBudget m) * (v.bitPrice s W : ℝ) ^ J⌋₊

abbrev bill (m : ℕ) (Q : Layer F x y) :=
  Assembly.Terminal.Rates.Size.mk F Q.template.scheme W (v.capacity s m Q) (v.depth s) Q.volume Q.height

theorem prices (n E : ℕ) : 1000 ≤ v.bitPrice s W ∧ v.bitPrice s W ≤ v.recordPrice s W E ∧
    v.recordPrice s W E ≤ v.hostPrice s W n E := by
  unfold hostPrice recordPrice bitPrice
  have := Nat.zero_le (W.w ^ W.power)
  omega

namespace Current
variable {v s} {Q : Layer F x y} {n m E : ℕ} (h : v.Current s n m v.j E Q)
  (upper : Q.template.scheme.m ≤ 4 * Nat.clog 2 n)

local notation "B" => v.bitPrice s W
local notation "T" => v.recordPrice s W E
local notation "H" => v.hostPrice s W n E
local notation "bill₀" => v.bill s W m Q
local notation "Y" => (2 ^ Q.template.scheme.m)
local notation "Z" => (2 ^ (Q.template.scheme.m + Q.template.scheme.h))
local notation "X" => (v.capacity s m Q - 2 ^ Q.template.scheme.m + (wd x + wd y))
include h

theorem bill_bits : (bill₀).B ≤ B := by
  have hh := h.terminal_height
  change 1000 + W.W + Assembly.Terminal.height Q.template.scheme (v.depth s) + Q.height ≤ _
  unfold bitPrice
  omega

theorem bill_records : (bill₀).T ≤ T := by
  have hu := h.bill_bits W
  have hℓ := h.bits le_rfl
  change (bill₀).B + 2 ^ Q.template.scheme.d + Q.template.scheme.ℓ ≤ B + 8 + v.box (E + E)
  rw [h.degree]
  omega

include upper in
theorem bill_hosts : (bill₀).M ≤ H := by
  have ht := h.bill_records W
  change (bill₀).T + Q.template.scheme.m + W.w + W.w ^ W.power ≤ _
  unfold hostPrice
  omega

theorem bill_spans : (bill₀).spans ≤ Z * 32 := by
  change Y * 2 ^ (Q.template.scheme.h + Q.template.scheme.k + Q.template.scheme.e) ≤ _
  rw [h.ready.1, add_zero, pow_add, ← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h.ports)

theorem bill_volume : (bill₀).volume = 2 * Y + X := by
  change v.capacity s m Q + Q.volume = _
  have := h.volume
  have hh : Y ≤ v.capacity s m Q := Nat.le_add_right ..
  omega

theorem bill_arity : 2 ^ (Q.template.scheme.e + v.depth s) + 64 * (bill₀).T ≤ v.endCap s W E := by
  have hb := h.bill_records W
  have he := Nat.mul_le_mul_right (s.D * v.finalWidth) (show 2 ^ Q.template.scheme.e ≤ 32 from
    Nat.pow_le_pow_right (by decide) h.ports)
  rw [pow_add, v.depth_eq, endCap, mul_assoc]
  omega

include upper in
theorem readCost : 4 * Q.snapshot.port.width ≤ Y * (100 * H) + Z * (4 * T) + X * (8 * B) := by
  have hp := v.prices s W n E
  have hH : Q.template.scheme.m + 2 ≤ H := by
    unfold hostPrice
    have := Nat.zero_le (W.w ^ W.power)
    omega
  have hT : Q.template.scheme.ℓ + Q.template.count ≤ T := (h.bits le_rfl).trans (Nat.le_add_left ..)
  have hB : Q.height + 1 ≤ B := by have := h.height; unfold bitPrice; omega
  have hX : Q.volume ≤ Y + X := by have := h.volume; omega
  have hfmt : Q.template.format.width ≤ Y * (8 * H + 2 + 2 ^ Q.template.scheme.h * T) := by
    rw [Template.width, h.degree]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hH) 2)
      (Nat.mul_le_mul_left _ hT))
  calc
    4 * Q.snapshot.port.width ≤ 4 * (Y * (8 * H + 2 + 2 ^ Q.template.scheme.h * T) + B * (2 * (Y + X))) :=
      Nat.mul_le_mul_left _ (Q.width.trans (Nat.add_le_add hfmt (Nat.mul_le_mul hB (Nat.mul_le_mul_left _ hX))))
    _ = Y * (32 * H + 8 + 8 * B) + Z * (4 * T) + X * (8 * B) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr; omega

end Current
end Unification.OmegaNetworks.Compression.Rounds.Levels
end

/-! # Paying for the final evaluator from the common seat and charge budgets -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels.Current
open Assembly Contraction

private theorem absorb (x j : ℕ) (hx : 1000 ≤ x) : 100 * x + 32 * x ^ j ≤ x ^ (j + 2) := by
  have h := Nat.le_self_pow (show j + 1 ≠ 0 by omega) x
  have g : x ^ j ≤ x ^ (j + 1) := Nat.pow_le_pow_right (show 0 < x by omega) (Nat.le_succ j)
  calc
    _ ≤ x ^ (j + 1) * 132 := by omega
    _ ≤ x ^ (j + 1) * x := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ ..).symm

private theorem combine (Y Z X H T B j : ℕ) (hb : 1000 ≤ B) (ht : B ≤ T) (hh : T ≤ H) :
    (Y * (100 * H) + Z * (4 * T) + X * (8 * B)) + (Y * H ^ j + Z * 32 * T ^ j + (2 * Y + X) * B ^ j) ≤
    Y * H ^ (j + 2) + Z * T ^ (j + 2) + X * B ^ (j + 2) := by
  have hz := Nat.pow_le_pow_left (ht.trans hh) j
  have h₁ := absorb H j (hb.trans (ht.trans hh))
  have h₂ := absorb T j (hb.trans ht)
  have h₃ := absorb B j hb
  calc
    _ = Y * (100 * H + H ^ j + 2 * B ^ j) + Z * (4 * T + 32 * T ^ j) + X * (8 * B + B ^ j) := by ring
    _ ≤ _ := by gcongr <;> omega

variable {δ : ℝ} {p : Design δ} {M : ℕ} {v : Levels p M} {s : Plan}
  {F : Type} [Field F] {x y : Wire} {Q : Layer F x y} {n m E : ℕ}
  (h : v.Current s n m v.j E Q) (W : Prices F) (upper : Q.template.scheme.m ≤ 4 * Nat.clog 2 n)

local notation "B" => v.bitPrice s W
local notation "T" => v.recordPrice s W E
local notation "H" => v.hostPrice s W n E
local notation "bill₀" => v.bill s W m Q
local notation "Y" => (2 ^ Q.template.scheme.m)
local notation "Z" => (2 ^ (Q.template.scheme.m + Q.template.scheme.h))
local notation "X" => (v.capacity s m Q - 2 ^ Q.template.scheme.m + (wd x + wd y))
include h upper

private theorem terminal_bill (j : ℕ) :
    4 * Q.snapshot.port.width + (bill₀).bound j ≤ Y * H ^ (j + 2) + Z * T ^ (j + 2) + X * B ^ (j + 2) := by
  have ht := h.bill_records W
  have hb := h.bill_bits W
  have hm := h.bill_hosts W upper
  have hz := h.bill_spans W
  have hs : (bill₀).bound j ≤ Y * H ^ j + Z * 32 * T ^ j + (2 * Y + X) * B ^ j := by
    rw [Terminal.Rates.Size.bound, h.bill_volume W]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm j))
      (Nat.mul_le_mul hz (Nat.pow_le_pow_left ht j))) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb j))
  obtain ⟨h₁, h₂, h₃⟩ := v.prices s W n E
  exact (Nat.add_le_add (h.readCost W upper) hs).trans (combine _ _ _ _ _ _ _ h₁ h₂ h₃)

theorem endCost_le (j : ℕ) :
    4 * Q.snapshot.port.width + (bill₀).bound j ≤ v.endCost s W n m E (wd x + wd y) (j + 2) := by
  refine (h.terminal_bill W upper j).trans (Nat.le_floor ?_)
  let N := p.overhead ^ v.j * v.allocation m
  have h₁ : (Y : ℝ) ≤ N / (2 : ℝ) ^ v.remaining := v.host_budget (h.terminal rfl).2.1.ge h.seats
  have h₂ : (Z : ℝ) ≤ N := by exact_mod_cast h.seats
  have h₃ : ((X : ℕ) : ℝ) ≤ ((wd x + wd y : ℕ) : ℝ) + 256 * s.D / s.floor * v.finalBudget m := by
    have hc := h.capacity_le
    have hu : Y ≤ v.capacity s m Q := Nat.le_add_right ..
    rw [Nat.cast_add, Nat.cast_sub hu, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  calc
    _ = (Y : ℝ) * (H : ℝ) ^ (j + 2) + (Z : ℝ) * (T : ℝ) ^ (j + 2) + ((X : ℕ) : ℝ) * (B : ℝ) ^ (j + 2) := by push_cast; rfl
    _ ≤ (N / (2 : ℝ) ^ v.remaining) * (H : ℝ) ^ (j + 2) + N * (T : ℝ) ^ (j + 2) +
        (((wd x + wd y : ℕ) : ℝ) + 256 * s.D / s.floor * v.finalBudget m) * (B : ℝ) ^ (j + 2) := by gcongr
    _ = _ := by unfold N; ring

end Unification.OmegaNetworks.Compression.Rounds.Levels.Current
end

/-!
# Paying for the terminal network

Long addresses are charged once per host. The short records are
charged once per block, and the bit price applies only to live
terminal volume and the original exterior.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels
open Contraction

variable {δ : ℝ} {p : Design δ} {M n E B C J q T₀ R : ℕ}
    {a b ξ τ σ J₀ : ℝ} {F : Type} [Field F]

def terminalFactor (p : Design δ) (s : Plan) (q J : ℕ) (J₀ : ℝ) :=
  (1000 + 64 * (2 : ℝ) ^ (2 * p.groupRate * q) + 32 * s.D + 256 * s.D / s.floor) * (2048 * (J₀ + 1)) ^ (J + 1)

theorem terminalFactor_one (p : Design δ) (s : Plan) (q J : ℕ) (hJ : 0 ≤ J₀) :
    1 ≤ terminalFactor p s q J J₀ := by
  have hs : 0 ≤ 256 * (s.D : ℝ) / s.floor := by unfold Plan.floor; positivity
  unfold terminalFactor
  refine one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ (by linarith))
  linarith [show 0 ≤ (2 : ℝ) ^ (2 * p.groupRate * q) by positivity, Nat.cast_nonneg (α:=ℝ) s.D]

theorem paid_finish (v : Levels p M) (s : Plan) (W : Prices F) (m e : ℕ)
    (ready : v.Suits n T₀ a b ξ) (fit : v.Fits n B C)
    (exponent : (E + E) * (J + 1) ≤ C)
    (hh : 2 ≤ (Nat.clog 2 n : ℝ)) (hl : 1 ≤ Real.log (Nat.clog 2 n))
    (hτ : 0 ≤ τ) (hτσ : ((J + 1 : ℕ) : ℝ) * τ ≤ σ)
    (hw : (W.W : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ τ)
    (wide : W.w + W.w ^ W.power ≤ (Nat.clog 2 n) ^ R)
    (reserve : (7 + max R 1) * (J + 1) ≤ M) (enough : C ≤ q * p.groupRate)
    (hq : (p.groupRate * q : ℕ) * a ≤ b) (hJ : 0 ≤ J₀)
    (logSpan : ((v.span + s.d + s.p + 1 : ℕ) : ℝ) ≤ J₀ * (Real.log (Nat.clog 2 n)) ^ 2) :
    let h : ℝ := Nat.clog 2 n
    let K := terminalFactor p s q J J₀ * (Real.log h) ^ (2 * (J + 1)) * h ^ σ
    (v.endCap s W E : ℝ) ≤ K * (p.D * (v.finalWidth : ℝ)) ∧
      (v.endCost s W n m E (v.batch * e) J : ℝ) ≤ K * v.expense h m e q := by
  intro h K
  let Z := 2048 * (J₀ + 1) * (Real.log h) ^ 2 * h ^ τ
  let V := (2048 * (J₀ + 1)) ^ (J + 1) * (Real.log h) ^ (2 * (J + 1)) * h ^ σ
  let X : ℝ := v.box (E + E)
  let D := (2 : ℝ) ^ (2 * p.groupRate * q)
  let c : ℝ := 256 * s.D / s.floor
  have hc : 0 ≤ c := by unfold c Plan.floor; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  have hK : K = (1000 + 64 * D + 32 * s.D + c) * V := by unfold K terminalFactor D c V; ring
  have hh' : 1 ≤ h := by linarith
  have hy : 1 ≤ h ^ τ := Real.one_le_rpow hh' hτ
  have hz₀ : 1 ≤ (J₀ + 1) * (Real.log h) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hl)
  have hz₁ : 1 ≤ Z := by
    unfold Z
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hz₀]) hy
  have hv : Z ^ (J + 1) ≤ V := by
    unfold Z V
    rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_mul_natCast (by positivity), mul_comm τ]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh' hτσ) (by positivity)
  have hz : Z ^ J ≤ V := (pow_le_pow_right₀ hz₁ (Nat.le_succ J)).trans hv
  have large : Z ≤ V := by simpa using (pow_le_pow_right₀ hz₁ (Nat.le_add_left 1 J)).trans hv
  have vv := hz₁.trans large
  have small : V ≤ K := by
    rw [hK]
    exact le_mul_of_one_le_left (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) s.D])
  have hp : 1 ≤ X := by unfold X box; push_cast; exact one_le_pow₀ (by norm_num)
  have budget : X ^ (J + 1) ≤ (v.box C : ℝ) := by
    unfold X
    rw [← Nat.cast_pow, ← box_mul]
    exact_mod_cast v.box_mono exponent
  have cap : X ≤ (v.box C : ℝ) := by
    simpa using (pow_le_pow_right₀ hp (Nat.le_add_left 1 J)).trans budget
  have hs : (v.box C : ℝ) ≤ (2 : ℝ) ^ (q * v.group) := by exact_mod_cast v.box_le_group_power enough
  have hX : X ^ J ≤ (2 : ℝ) ^ (q * v.group) := (pow_le_pow_right₀ hp (Nat.le_succ J)).trans (budget.trans hs)
  have bit : (v.bitPrice s W : ℝ) + 9 ≤ Z := by
    let U := (J₀ + 1) * (Real.log h) ^ 2
    have hi : ((v.span + s.d + s.p : ℕ) : ℝ) ≤ U := by
      refine (Nat.cast_le.mpr (Nat.le_succ _)).trans (logSpan.trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hv : 1 ≤ U := hz₀
    have h₁ := le_mul_of_one_le_right (by linarith : 0 ≤ U) hy
    have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ h ^ τ) hv
    have he : Z = 2048 * (U * h ^ τ) := by unfold Z U; ring
    rw [he, bitPrice, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    change (W.W : ℝ) ≤ h ^ τ at hw
    linarith only [hi, hv, hw, h₁, h₂]
  have recd : (v.recordPrice s W E : ℝ) ≤ Z * X := by
    rw [recordPrice, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
    change (v.bitPrice s W : ℝ) + 8 + X ≤ _
    nlinarith only [bit, mul_nonneg (sub_nonneg.mpr hz₁) (sub_nonneg.mpr hp)]
  have hlive : 1 ≤ (v.finalWidth : ℝ) := by unfold finalWidth; push_cast; exact one_le_pow₀ (by norm_num)
  constructor
  · have hD : 1 ≤ (p.D : ℝ) := by exact_mod_cast (show 1 ≤ p.D by have := p.large; omega)
    have hR : (v.recordPrice s W E : ℝ) ≤ V * (D * v.finalWidth) :=
      recd.trans (mul_le_mul large (cap.trans (hs.trans (ready.group_power_le_width hq))) (by linarith) (by linarith))
    calc
      _ = 3 + 32 * (s.D : ℝ) * v.finalWidth + 64 * v.recordPrice s W E := by unfold endCap; push_cast; rfl
      _ ≤ 3 * (V * v.finalWidth) + 32 * (s.D : ℝ) * (V * v.finalWidth) + 64 * (V * (D * v.finalWidth)) := by
        have h₁ := one_le_mul_of_one_le_of_one_le vv hlive
        have h₂ := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ v.finalWidth) vv
        gcongr; linarith
      _ = (3 + 64 * D + 32 * s.D) * V * v.finalWidth := by ring
      _ ≤ K * v.finalWidth := by
        rw [hK]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity))
          (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hD) (by linarith)
  · have hhost : (v.hostPrice s W n E : ℝ) ≤ Z * h ^ (7 + max R 1) := by
      let r := max R 1
      have hx : X ≤ h := cap.trans (Nat.cast_le.mpr fit.small)
      have hhR : h ≤ h ^ r := by simpa only [pow_one] using pow_le_pow_right₀ hh' (le_max_right R 1)
      have hu : (W.w : ℝ) + (W.w : ℝ) ^ W.power ≤ h ^ R := by unfold h; exact_mod_cast wide
      have hu' := hu.trans (pow_le_pow_right₀ hh' (le_max_left R 1))
      have ht : (v.recordPrice s W E : ℝ) ≤ Z * h ^ r :=
        recd.trans (mul_le_mul_of_nonneg_left (hx.trans hhR) (by linarith))
      have hp' := le_mul_of_one_le_left (by positivity : 0 ≤ h ^ r) hz₁
      have hwide : (6 : ℝ) ≤ h ^ 7 := le_trans (by norm_num : (6 : ℝ) ≤ 2 ^ 7)
        (pow_le_pow_left₀ (by norm_num) hh _)
      calc
        _ ≤ 6 * (Z * h ^ r) := by
          unfold hostPrice; push_cast
          change (v.recordPrice s W E : ℝ) + 4 * h + W.w + (W.w : ℝ) ^ W.power ≤ _
          linarith only [ht, hu', hhR, hp']
        _ ≤ h ^ 7 * (Z * h ^ r) := mul_le_mul_of_nonneg_right hwide (by positivity)
        _ = _ := by rw [pow_add]; ring
    have hosts : (v.hostPrice s W n E : ℝ) ^ J ≤ V * h ^ M := calc
      _ ≤ (Z * h ^ (7 + max R 1)) ^ J := pow_le_pow_left₀ (by positivity) hhost _
      _ ≤ _ := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul hz (pow_le_pow_right₀ hh' ((Nat.mul_le_mul_left _ (Nat.le_succ J)).trans reserve))
          (by positivity) (by positivity)
    have recs : (v.recordPrice s W E : ℝ) ^ J ≤ V * (2 : ℝ) ^ (q * v.group) :=
      (pow_le_pow_left₀ (by positivity) recd _).trans (by rw [mul_pow]; gcongr)
    have bits : (v.bitPrice s W : ℝ) ^ J ≤ V := (pow_le_pow_left₀ (by positivity) (by linarith only [bit]) J).trans hz
    have hfin : 0 ≤ v.finalBudget m := by unfold finalBudget; positivity
    have hcv : c * V ≤ K := by rw [hK]; gcongr; linarith [Nat.cast_nonneg (α:=ℝ) s.D]
    let N : ℝ := (p.overhead ^ v.j * v.allocation m : ℕ)
    let U : ℝ := (v.batch * e : ℕ)
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have hU : 0 ≤ U := Nat.cast_nonneg _
    unfold endCost
    refine (Nat.floor_le (by positivity)).trans ?_
    calc
      _ ≤ N * ((V * h ^ M) / (2 : ℝ) ^ v.remaining + V * (2 : ℝ) ^ (q * v.group)) + (U + c * v.finalBudget m) * V := by gcongr
      _ = V * (N * ((2 : ℝ) ^ (q * v.group) + h ^ M / (2 : ℝ) ^ v.remaining) + U) + c * V * v.finalBudget m := by ring
      _ ≤ K * (N * ((2 : ℝ) ^ (q * v.group) + h ^ M / (2 : ℝ) ^ v.remaining) + U) + K * v.finalBudget m :=
        add_le_add (mul_le_mul_of_nonneg_right small (by positivity)) (mul_le_mul_of_nonneg_right hcv hfin)
      _ = _ := by unfold expense N U; ring

end Unification.OmegaNetworks.Compression.Rounds.Levels
end

/-! # An absolute bound for finishing any admissible terminal layer -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels
open Assembly Contraction

theorem Current.finish : ∃ J : ℕ,
    ∀ {δ : ℝ} {p : Design δ} {M : ℕ} {v : Levels p M} {s : Plan}
      {F : Type} [Field F] {x y : Wire} {Q : Layer F x y} {n m E B C : ℕ}
      (W : Prices F), v.Current s n m v.j E Q → v.Fits n B C → m ≤ n ^ 2 →
        s.d + s.p ≤ 2 ^ v.j → 16 * Nat.clog 2 n ≤ W.w →
        ∃ L : Finset (Table F), L.card ≤ 3 ∧
          Finishes F (v.endCap s W E) L Q.snapshot (v.endCost s W n m E (wd x + wd y) J) := by
  obtain ⟨J, run⟩ := Layer.terminal
  refine ⟨J + 2, ?_⟩
  intro δ p M v s F _ x y Q n m E B C W h fit hm hs hw
  let z := v.bill s W m Q
  obtain ⟨hm', _, hr⟩ := h.terminal_space fit hm hs hw
  have cap : 3 ≤ v.endCap s W E := by unfold endCap; omega
  have room : 2 ^ z.p * (z.w * (2 ^ z.S.m + 2 ^ z.S.m)) < 2 ^ W.w := by
    rw [max_comm] at hr
    exact hr
  have arity := (Terminal.arity_le z).trans (h.bill_arity W)
  let L := Terminal.labels z.S z.t z.w
  refine ⟨L, Terminal.labels_card .., ?_⟩
  obtain ⟨k, hk, done⟩ := run F x y Q W z.V z.t hm' room h.fits_terminal _ (↑L) cap arity Set.Subset.rfl
  exact ⟨k, hk.mono (h.endCost_le W ((Nat.le_add_right ..).trans (h.long fit le_rfl hm)) J), done⟩

end Unification.OmegaNetworks.Compression.Rounds.Levels
end

/-! # Selecting the grouping of every state at an intermediate round -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels
open Assembly

variable {δ : ℝ} {p : Design δ} {M : ℕ} {v : Levels p M} {s : Plan}
  {F : Type} [Field F] {x y : Wire} {Q : Layer F x y} {n m i E : ℕ}

theorem Suits.exterior {T₀ : ℕ} {a b ξ : ℝ} (hs : v.Suits n T₀ a b ξ) (hi : i ≤ v.j)
    (he : ((wd x + wd y : ℕ) : ℝ) ≤ m * (Nat.clog 2 n : ℝ) ^ (-(2 * a))) :
    ((wd (copies x v.batch) + wd (copies y v.batch) : ℕ) : ℝ) * p.D ≤ v.budget m i := by
  obtain ⟨_, hh, _, _, _, _, _, _, hsize, _⟩ := hs
  have hgain : (p.D : ℝ) * (2 : ℝ) ^ (p.gain * i) ≤ (Nat.clog 2 n : ℝ) ^ (2 * a) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hi))
      (by positivity)).trans hsize
  have hscale : ((wd x + wd y : ℕ) : ℝ) * (p.D * (2 : ℝ) ^ (p.gain * i)) ≤ m := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv] at he
    exact (mul_le_mul_of_nonneg_left hgain (by positivity)).trans ((le_div_iff₀ (by positivity)).mp he)
  rw [budget, Design.budget, le_div_iff₀ (by positivity), wd_copies, wd_copies, ← mul_add, Nat.cast_mul]
  calc
    _ = (v.batch : ℝ) * (((wd x + wd y : ℕ) : ℝ) * (p.D * (2 : ℝ) ^ (p.gain * i))) := by ring
    _ ≤ (v.batch : ℝ) * m := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ ≤ 256 * (m : ℝ) * v.batch * (v.stack + 1) := by
      rw [mul_comm (v.batch : ℝ)]
      exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num))
        (by positivity)).trans (le_mul_of_one_le_right (by positivity) (by simp))
    _ = _ := by rw [← budget_zero, budget, Design.budget, mul_zero, pow_zero, div_one]

theorem live (Q : Layer F x y) (he : 0 < wd x + wd y) (j : Q.State) : Nonempty (Q.board j).V := by
  have hp : Nonempty (slots x ⊕ slots y) := Fintype.card_pos_iff.mp (by simpa using he)
  obtain ⟨w⟩ := hp
  exact ⟨((Q.board j).place (Packing.portEnd (Q.board j).diagram w)).1⟩

namespace Current
variable (cur : v.Current s n m i E Q)
include cur

theorem group_le (hi : i < v.j) : v.group ≤ Q.template.scheme.h :=
  (Nat.le_mul_of_pos_left _ p.steps_pos).trans (cur.enough hi)

theorem binning (hi : i < v.j) {P b d : ℕ}
    (sc : SphereScale.Scales ((4 * 5) ^ 300) 10 s.D (v.width i) P b d) :
    Q.template.Binning (Q.template.scheme.h - v.group) s.D (v.width i) (d * b) s.floor := by
  have hg : 0 < v.group := lt_of_lt_of_le (by have := p.overhead_large; omega : 0 < p.overhead)
    v.overhead_le_group
  have ht := cur.group_le hi
  refine ⟨by omega, ?_, sc.Tpos, sc.Rpos, sc.smallR, by unfold Plan.floor Plan.M Plan.D; positivity⟩
  exact (lt_mul_of_one_lt_left (by positivity) (by decide)).trans_le sc.degree

def trials {a R : ℕ} (b : Q.template.Binning a s.D (v.width i) R s.floor)
    (ha : a + v.group = Q.template.scheme.h) (hd : s.D ≤ p.overhead) (hi : i ≤ v.j)
    (he : ((wd x + wd y : ℕ) : ℝ) * s.D ≤ v.budget m i) :
    ∀ j, b.Trial (Q.presents j) (v.budget m i) := by
  refine Q.trial b cur.ready cur.loopless ?_ he
  intro j
  have hc : Fintype.card (Q.board j).V ≤ 2 ^ Q.template.scheme.m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (Q.presents j).host.injective
  have hs : (Q.board j).seats ≤ 2 ^ (Q.template.scheme.m + Q.template.scheme.h) := by
    rw [Board.seats, pow_add]
    exact Nat.mul_le_mul_right _ hc
  rw [show Q.template.scheme.h - a = v.group by omega]
  refine le_trans ?_ (cur.slack hi hd)
  rw [mul_assoc, mul_comm ((Q.board j).seats : ℝ)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by positivity)

end Current
end Unification.OmegaNetworks.Compression.Rounds.Levels
end

/-! # Domination of the grouping cost by the common phase scale -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels
open Assembly Contraction

def groupPower : ℕ := 2 * Layer.masked_bound.choose + 1

namespace Current

variable {δ : ℝ} {p : Design δ} {M : ℕ} {v : Levels p M} {s : Plan}
  {F : Type} [Field F] {x y : Wire} {Q : Layer F x y} {n m i E a R : ℕ}

theorem group_size (cur : v.Current s n m i E Q)
    (bin : Q.template.Binning a s.D (v.width i) R s.floor) (price : Prices F)
    {B J K : ℕ} (ha : a + v.group = Q.template.scheme.h) (hm : bin.target.m ≤ price.w)
    (hk : groupPower ≤ K) :
    let u := v.groupPayload s B J Q.height
    bin.programArity (Q.height + 1) ≤ (BoundaryScale.short Q.template 1 u v.group price) ^ K ∧
      Q.maskedCost bin price ≤ BoundaryScale.cost (x := x) (y := y) Q.template 1 u v.group price K := by
  intro u
  let k := Layer.masked_bound.choose
  have hj : k ≤ K := by change 2 * k + 1 ≤ K at hk; omega
  have hd : Q.template.scheme.d ≤ 4 := by rw [cur.degree]; decide
  let t := Q.grouping bin price hd cur.ready.1
  let S := BoundaryScale.short Q.template 1 u v.group price
  let A := BoundaryScale.long Q.template 1 u v.group price
  let O := BoundaryScale.outer Q.template 1 u price
  have h₁ : t.short ≤ S := by
    change 1000000 + s.D + 2 ^ Template.Presents.Plan.depth s.D s.floor + Q.template.scheme.ℓ + Q.template.count+
      2 ^ Q.template.scheme.e + Q.template.scheme.h + 2 ^ (Q.template.scheme.h - a) + price.W + Q.height ≤ S
    rw [show Q.template.scheme.h - a = v.group by omega]
    unfold S BoundaryScale.short BoundaryScale.metadata BoundaryScale.base u groupPayload groupCoefficient
    omega
  have h₂ : t.bitBase ≤ O := by
    change 1000 + price.W + Q.height + Q.height ≤ O
    unfold O BoundaryScale.outer u groupPayload groupCoefficient
    have := Nat.two_pow_pos (Template.Presents.Plan.depth s.D s.floor)
    omega
  have hw := Nat.zero_le (price.w ^ price.power)
  have hl : 2 ≤ A := by change 2 ≤ 100 + price.w + price.w ^ price.power + S; omega
  have h₃ : t.long ≤ A ^ 2 := calc
    _ ≤ A + A := by
      have hh : Q.template.scheme.m ≤ price.w := (Nat.le_add_right ..).trans hm
      change t.short + Q.template.scheme.m + price.w + price.w ^ price.power ≤ A + A
      change _ ≤ (100 + price.w + price.w ^ price.power + S) + (100 + price.w + price.w ^ price.power + S)
      omega
    _ ≤ _ := by rw [← two_mul, pow_two]; exact Nat.mul_le_mul_right _ hl
  have hg : t.short ^ k ≤ S ^ K := (Nat.pow_le_pow_left h₁ k).trans
    (Nat.pow_le_pow_right ((lt_of_lt_of_le (by decide) t.short_two).trans_le h₁) hj)
  have he : t.bitBase ^ k ≤ O ^ K := (Nat.pow_le_pow_left h₂ k).trans
    (Nat.pow_le_pow_right ((lt_of_lt_of_le (by decide) t.bitBase_two).trans_le h₂) hj)
  have ht : t.long ^ k ≤ A ^ K :=
    ((Nat.pow_le_pow_left h₃ k).trans_eq (pow_mul ..).symm).trans
      (Nat.pow_le_pow_right (by omega) ((Nat.le_add_right _ _).trans hk))
  obtain ⟨w, c⟩ := Layer.masked_bound.choose_spec F x y _ _ _ _ _ Q bin price hd cur.ready.1 cur.volume
  exact ⟨w.trans hg, c.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ht)
    (Nat.mul_le_mul_left _ hg)) (Nat.mul_le_mul_left _ he))⟩

end Current
end Unification.OmegaNetworks.Compression.Rounds.Levels
end

/-! # Uniformly with the controlled sphere terms to contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels.Current
open Assembly

variable {δ : ℝ} {p : Design δ} {M : ℕ} {v : Levels p M} {s : Plan}
  {K F : Type} [Field K] [Field F] [Fintype F] [Algebra K F]
  {x y : Wire} {Q : Layer F x y} {n m i E B C a : ℕ}
  {char l b d z A J : ℕ} [ExpChar F char]
  (cur : v.Current s n m i E Q) (fit : v.Fits n B C)

include cur fit in
theorem publish (law : SphereScale.Controlled K s char l b A J)
    (sc : SphereScale.Scales ((4 * 5) ^ 300) 10 s.D (v.width i) (char ^ l) b d)
    (ready : SphereScale.Ready K 10 s.D ((4 * 5) ^ 300) (char ^ l) b d)
    (repr : A * (1 + v.width i) ^ A ≤ Fintype.card F) (field : Fintype.card F ≤ (Nat.clog 2 n) ^ B)
    (unit : 0 < s.b) (hz : 0 < z) (small : (s.b * z) * s.D ^ s.c ≤ v.width i) (big : v.width i ≤ z * s.M)
    (bin : Q.template.Binning a s.D (v.width i) (d * b) s.floor)
    (trial : ∀ j, bin.Trial (Q.presents j) (v.budget m i)) (price : Contraction.Prices F)
    (ha : a + v.group = Q.template.scheme.h) (hi : i ≤ v.j) (hm : m ≤ n ^ 2)
    (he : 0 < wd x + wd y) (margin : J + s.d + s.p + 1 ≤ 2 ^ v.j) (hw : 16 * Nat.clog 2 n ≤ price.w) :
    ∃ (U : Template F) (labels : Finset (Table F)),
      v.Passage Q U (1 + J) ∧ v.FrameBound Q U Q.height (frameRate s J) ∧
        U.scheme.k = 0 ∧ U.scheme.d ≤ J ∧ labels.card ≤ J ∧
        Transforms F (SphereScale.fullArity bin.target Q.height (v.precision s B) J) (↑labels)
          (Q.masked bin trial (Layer.panelRadius s.D)) (Contraction.publication U s (v.width i) (v.budget m i) z Q.height)
          (SphereScale.fullCost bin.target price Q.height (v.precision s B) (wd x + wd y) J) := by
  have hl := (Nat.mul_le_mul_left (s.b * z) (Nat.pow_le_pow_right sc.Dpos s.small)).trans small
  have hr := big.trans (Nat.mul_le_mul_right s.M (Nat.le_mul_of_pos_left z unit))
  obtain ⟨U, labels, height, lo, up, hk, hd, hp, hw', few, run⟩ :=
    law F (v.width i) d (v.precision s B) z sc ready repr (width_precision hi) (fit.field field)
      (Nat.mul_pos unit hz) hl hr x y Q a s.floor (v.budget m i) bin trial price
      (Levels.live Q he) (by rw [cur.degree]; decide) (cur.binSpace fit bin hi hm margin hw)
  exact ⟨U, labels, Passage.fromBin bin ha height lo up, cur.fromBin fit bin (by omega) hp hw', hk, hd, few, run⟩

end Unification.OmegaNetworks.Compression.Rounds.Levels.Current
end

/-! Charge a controlled concentration step to the pre-grouping budget. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels.Current
open Assembly Contraction SphereScale

variable {δ : ℝ} {p : Design δ} {M : ℕ} {v : Levels p M} {s : Plan}
  {F : Type} [Field F] {x y : Wire} {Q : Layer F x y} {n m i E a R : ℕ}

/-- A quadratic change of base and a quadratic multiplicity loss. -/
private theorem grouped_pow {x y b c J K : ℕ} (hx : x ≤ y * b ^ 2) (hb : 2 ≤ b)
    (hc : c ≤ b ^ 2) (hk : 3 * J + 4 ≤ K) : x * c ^ J ≤ y * b ^ K := by
  calc
    _ ≤ (y * b ^ 2) * (b ^ 2) ^ J := Nat.mul_le_mul hx (Nat.pow_le_pow_left hc J)
    _ = y * b ^ (2 + 2 * J) := by rw [mul_assoc, ← pow_mul, ← pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem sphere_work (cur : v.Current s n m i E Q)
    (bin : Q.template.Binning a s.D (v.width i) R s.floor) (price : Prices F)
    {B J K : ℕ} (ha : a + v.group = Q.template.scheme.h) (hm : bin.target.m ≤ price.w)
    (hk : 3 * J + 4 ≤ K) :
    let u := v.groupPayload s B J Q.height
    fullArity bin.target Q.height (v.precision s B) J ≤
      (BoundaryScale.short Q.template 1 u v.group price) ^ K ∧
    fullCost bin.target price Q.height (v.precision s B) (wd x + wd y) J ≤
      BoundaryScale.cost (x := x) (y := y) Q.template 1 u v.group price K := by
  let u := v.groupPayload s B J Q.height
  let T := BoundaryScale.short Q.template 1 u v.group price
  let L := BoundaryScale.long Q.template 1 u v.group price
  let O := BoundaryScale.outer Q.template 1 u price
  let A := portBase bin.target price Q.height
  let S := rowBase bin.target price Q.height (v.precision s B)
  have hu : 1000 + 2 * Levels.binBits s + binFactor s + v.precision s B + Q.height + J ≤ u := by
    unfold u groupPayload groupCoefficient
    have := Nat.two_pow_pos (Template.Presents.Plan.depth s.D s.floor)
    omega
  have hT : 2 + 2 ^ v.group + Q.template.scheme.h + u + Q.template.scheme.ℓ + price.W ≤ T := by
    unfold T BoundaryScale.short BoundaryScale.metadata BoundaryScale.base
    have := Nat.two_pow_pos Q.template.scheme.e
    omega
  have hL : T + price.w + price.w ^ price.power ≤ L := by
    change _ ≤ 100 + price.w + price.w ^ price.power + T
    omega
  have h₂ := Nat.two_pow_pos v.group
  have hp := Nat.zero_le (price.w ^ price.power)
  have hbits := cur.binBits bin
  have he := (Nat.lt_two_pow_self (n := bin.target.e)).le.trans hbits
  have ht := bin.shape.2.1
  have hA : A ≤ O := by unfold A O portBase BoundaryScale.outer; omega
  have hs : A + 2 ^ bin.target.e + v.precision s B ≤ T := by unfold A portBase; omega
  have hlabel := cur.binLabel bin
  have hshort : S ≤ T ^ 2 := calc
    _ ≤ T + binFactor s * T := by
      have hx := hlabel.trans (Nat.mul_le_mul_left _ (show Q.template.scheme.ℓ + 1 ≤ T by omega))
      change A + 2 ^ bin.target.e + bin.target.ℓ + v.precision s B ≤ _
      omega
    _ = (1 + binFactor s) * T := by ring
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have hlong : hostBase bin.target price Q.height (v.precision s B) ≤ L ^ 2 := calc
    _ ≤ 2 * L + binFactor s * L := by
      have hx := hlabel.trans (Nat.mul_le_mul_left _ (show Q.template.scheme.ℓ + 1 ≤ L by omega))
      change A + 2 ^ bin.target.e + bin.target.ℓ + v.precision s B + bin.target.m + price.w + price.w ^ price.power ≤ _
      omega
    _ = (2 + binFactor s) * L := by ring
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  constructor
  · calc
      _ ≤ J * S := by
        unfold fullArity S rowBase portBase
        apply Nat.mul_le_mul_left
        have := Nat.two_pow_pos bin.target.e
        omega
      _ ≤ T * T ^ 2 := Nat.mul_le_mul (by omega) hshort
      _ = T ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < T) (by omega)
  · have hosts : 2 ^ bin.target.m ≤ 2 ^ Q.template.scheme.m * L ^ 2 := by
      rw [bin.shape.1, show Q.template.scheme.h - a = v.group by omega, pow_add, pow_succ, pow_two]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    have seats : 2 ^ (bin.target.m + bin.target.h) ≤ 2 ^ (Q.template.scheme.m + Q.template.scheme.h) * T ^ 2 := by
      rw [pow_add, bin.capacity, ← pow_add, mul_comm 2]
      exact Nat.mul_le_mul_left _ ((show 2 ≤ T by omega).trans (Nat.le_self_pow (by decide) T))
    have ho : 0 < O := by unfold O BoundaryScale.outer; omega
    exact Nat.add_le_add
      (Nat.add_le_add (grouped_pow hosts (by omega : 2 ≤ L) hlong hk)
        (grouped_pow seats (by omega : 2 ≤ T) hshort hk))
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hA J).trans (Nat.pow_le_pow_right ho (by omega))))

end Unification.OmegaNetworks.Compression.Rounds.Levels.Current
end

/-! # A complete encoded round, with a uniform budget -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels.Current
open Assembly Contraction
open scoped Classical

variable {F K k : Type} [Field F] [Fintype F] [Field K] [Algebra K F] [Field k] [Algebra k F]
  {x y : Wire} {δ : ℝ} {p : Design δ} {M n m i E B C J G H q T₀ R z : ℕ}
  {v : Levels p M} {s : Plan} {Q : Layer F (copies x v.batch) (copies y v.batch)}
  {price : Prices F} {a b ξ τ σ J₀ : ℝ}

def roundCostFactor (s : Plan) (B J G H : ℕ) (J₀ : ℝ) :=
  2 * (2 * ((groupCoefficient s J + B + 128 : ℕ) : ℝ) * (J₀ + 1)) ^ G +
    (2 * ((frameRate s J + 2 : ℕ) : ℝ) * (J₀ + 1)) ^ H

set_option maxHeartbeats 2000000 in
theorem paid_round (cur : v.Current s n m i E Q) (level : v.Suits n T₀ a b ξ) (fit : v.Fits n B C)
    {char l b₀ d A : ℕ} [ExpChar F char]
    (law : SphereScale.Controlled K s char l b₀ A J)
    (restart : Restarts k s J H)
    (ok : Admissible p s (1 + J) (frameRate s J) H E C)
    (sc : SphereScale.Scales ((4 * 5) ^ 300) 10 s.D (v.width i) (char ^ l) b₀ d)
    (ready : SphereScale.Ready K 10 s.D ((4 * 5) ^ 300) (char ^ l) b₀ d)
    (repr : A * (1 + v.width i) ^ A ≤ Fintype.card F) (field : Fintype.card F ≤ (Nat.clog 2 n) ^ B)
    (hs : s.Fits) (unit : 0 < s.b) (overhead : 0 < s.K)
    (hz : 0 < z) (low : (s.b * z) * s.D ^ s.c ≤ v.width i) (high : v.width i ≤ z * s.M)
    (hD : p.D = s.D) (hOver : s.D ≤ p.overhead)
    (hi : i < v.j) (hm : n ≤ m) (hm' : m ≤ n ^ 2)
    (he₀ : 0 < wd x + wd y) (he : ((wd x + wd y : ℕ) : ℝ) ≤ m * (Nat.clog 2 n : ℝ) ^ (-(2 * a)))
    (margin₁ : J + s.d + s.p + 1 ≤ 2 ^ v.j)
    (margin₂ : groupCoefficient s J + s.d + s.p + 2 * E + 6 ≤ 2 ^ v.j)
    (margin₃ : frameRate s J + 2 * E + 1 ≤ 2 ^ v.j)
    (hG₁ : groupPower ≤ G) (hG₂ : 3 * J + 4 ≤ G) (hH : 0 < H)
    (exponent : (5 + 2 * E + p.groupRate + 6) * G ≤ C) (enough : C ≤ q * p.groupRate)
    (hq : (p.groupRate * q : ℕ) * a ≤ b) (hh : 2 ≤ (Nat.clog 2 n : ℝ))
    (hl : 1 ≤ Real.log (Nat.clog 2 n)) (hτ : 0 ≤ τ)
    (hGτσ : (G : ℝ) * τ ≤ σ) (hHτσ : (H : ℝ) * τ ≤ σ) (hσ : σ ≤ 1)
    (hw : (price.W : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ τ)
    (space : 16 * Nat.clog 2 n ≤ price.w)
    (wide : price.w + price.w ^ price.power ≤ (Nat.clog 2 n) ^ R)
    (reserveG : (7 + max R 1) * G ≤ M) (reserveH : (7 + max R 1) * H ≤ M)
    (hJ : 0 ≤ J₀)
    (span : ((v.span + s.d + s.p + 1 : ℕ) : ℝ) ≤ J₀ * (Real.log (Nat.clog 2 n)) ^ 2) :
    let h : ℝ := Nat.clog 2 n
    ∃ (P : Layer F (copies x v.batch) (copies y v.batch)) (L : Finset (Table F)) (u t : ℕ),
      v.Current s n m (i + 1) E P ∧ L.card ≤ (5 + J + 2 ^ H) * (Nat.clog 2 n) ^ 2 ∧
      (u : ℝ) ≤ (2 : ℝ) ^ (max G H + 2 * p.groupRate * q) * h ^ σ * (p.D * (v.finalWidth : ℝ)) ∧
      (t : ℝ) ≤ roundCostFactor s B J G H J₀ * (Real.log h) ^ (2 * max G H) * h ^ σ * v.expense h m (wd x + wd y) q ∧
      Transforms F u L Q.snapshot P.snapshot t := by
  let t := Q.template.scheme.h - v.group
  let bin := cur.binning hi sc
  have ht : t + v.group = Q.template.scheme.h := Nat.sub_add_cancel (cur.group_le hi)
  have he₁ := level.exterior hi.le he
  rw [hD] at he₁
  let trial := cur.trials bin ht hOver hi.le he₁
  have he₂ : 0 < wd (copies x v.batch) + wd (copies y v.batch) := by
    rw [wd_copies, wd_copies, ← mul_add]
    exact Nat.mul_pos (by unfold Levels.batch; positivity) he₀
  have hzT : z ≤ v.width i :=
    ((Nat.le_mul_of_pos_left _ unit).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by have := s.two hs; omega) _))).trans low
  obtain ⟨D, L₁, pass, data, hk, hd, hL₁, sphere⟩ := cur.publish fit law sc ready repr field unit hz low high
    bin trial price ht hi.le hm' he₂ margin₁ space
  have field' : Nat.card F ≤ (Nat.clog 2 n) ^ B := by rw [Nat.card_eq_fintype_card]; exact field
  have rq := cur.requirements pass data ok fit hi margin₃ hs unit overhead hm hm' hz low high hd hk field' space
  obtain ⟨finish, next, finishFew, finishArity, finishCost⟩ := cur.paid_restart level fit pass data ok hi margin₃
    hH overhead hzT rq restart hh hl hτ hHτσ hσ hw wide reserveH enough hq hJ span
  have extSpace : Q.template.scheme.m + 5 * (Q.template.scheme.h - t) + Q.height + 4 ≤ price.w := by
    have h₁ := cur.long fit hi.le hm'
    have h₂ := fit.group
    have h₃ := Nat.lt_two_pow_self.le.trans h₂
    have h₄ : 4 * v.span ≤ Nat.clog 2 n := fit.four_span.trans fit.group
    have h₅ := margin₁.trans ((Nat.pow_le_pow_right (by decide) v.rounds_le_group).trans h₂)
    have h₆ := cur.height
    have h₇ : 2 ≤ Nat.clog 2 n := by exact_mod_cast hh
    omega
  have hp₀ : 1 ≤ Nat.clog 2 n := by
    exact_mod_cast (show (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) by linarith)
  have baseAddr : 1 ≤ Q.template.scheme.m := hp₀.trans cur.address
  have masked := Q.masked_transfer bin trial price (Layer.panelRadius s.D)
    (by rw [cur.degree]; decide) baseAddr extSpace
  have newAddr : bin.target.m ≤ price.w :=
    (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (cur.binSpace fit bin hi.le hm' margin₁ space))
  have maskBound := cur.group_size bin price (B:=B) (J:=J) (K:=G) ht newAddr hG₁
  have waveBound := cur.sphere_work bin price (B:=B) (J:=J) (K:=G) ht newAddr hG₂
  obtain ⟨_, groupArity, groupCost⟩ := cur.paid_group level fit hi.le margin₂ (by omega : 0 < G) exponent
    hh hl hτ hGτσ hσ hw wide reserveG enough hq hJ span
  have h₀ := (Nat.cast_le.mpr maskBound.1).trans groupArity
  have h₁ := (Nat.cast_le.mpr waveBound.1).trans groupArity
  let keys := (bin.programKeys (Q.height + 1) ∪ L₁) ∪ finish.keys
  have net := (masked.comp_union sphere).comp_union finish.transfer
  refine ⟨finish.next, keys, _, _, next, ?_, ?_, ?_, net⟩
  · have hc₁ := Finset.card_union_le (bin.programKeys (Q.height + 1) ∪ L₁) finish.keys
    have hc₂ := Finset.card_union_le (bin.programKeys (Q.height + 1)) L₁
    have hc := hc₁.trans (Nat.add_le_add hc₂ le_rfl)
    refine hc.trans ((Nat.add_le_add (Nat.add_le_add (bin.few _) hL₁) finishFew).trans ?_)
    rw [add_mul]
    have hp₂ : 0 < (Nat.clog 2 n) ^ 2 := pow_pos (Nat.zero_lt_one.trans_le hp₀) _
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hp₂) le_rfl
  · have hₛ : (2 : ℝ) ^ (G + 2 * p.groupRate * q) ≤ (2 : ℝ) ^ (max G H + 2 * p.groupRate * q) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.le_max_left ..) _)
    have hᵣ : (2 : ℝ) ^ (H + 2 * p.groupRate * q) ≤ (2 : ℝ) ^ (max G H + 2 * p.groupRate * q) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.le_max_right ..) _)
    have hpow : 0 ≤ (Nat.clog 2 n : ℝ) ^ σ := by positivity
    have hwidth : 0 ≤ (p.D : ℝ) * (v.finalWidth : ℝ) := by positivity
    have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hₛ hpow) hwidth
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hᵣ hpow) hwidth
    rw [Nat.cast_max, Nat.cast_max]
    exact max_le (max_le (h₀.trans g) (h₁.trans g)) (finishArity.trans h)
  · let h : ℝ := Nat.clog 2 n
    let d₁ : ℝ := (2 * ((groupCoefficient s J + B + 128 : ℕ) : ℝ) * (J₀ + 1)) ^ G
    let d₂ : ℝ := (2 * ((frameRate s J + 2 : ℕ) : ℝ) * (J₀ + 1)) ^ H
    let U := h ^ σ * v.expense h m (wd x + wd y) q
    have hU : 0 ≤ U := by unfold U Levels.expense Levels.finalBudget; positivity
    have g₀ := (Nat.cast_le.mpr maskBound.2).trans groupCost
    have g₁ := (Nat.cast_le.mpr waveBound.2).trans groupCost
    have g₂ : (_ : ℝ) ≤ d₂ * (Real.log h) ^ (2 * H) * U := finishCost.trans_eq (by unfold U; ring)
    have hleG : (Real.log h) ^ (2 * G) ≤ (Real.log h) ^ (2 * max G H) :=
      pow_le_pow_right₀ hl (Nat.mul_le_mul_left _ (Nat.le_max_left ..))
    have hleH : (Real.log h) ^ (2 * H) ≤ (Real.log h) ^ (2 * max G H) :=
      pow_le_pow_right₀ hl (Nat.mul_le_mul_left _ (Nat.le_max_right ..))
    have cG : d₁ * (Real.log h) ^ (2 * G) * h ^ σ * v.expense h m (wd x + wd y) q ≤
        d₁ * (Real.log h) ^ (2 * max G H) * U := by
      calc
        _ = d₁ * (Real.log h) ^ (2 * G) * U := by unfold U; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hleG (by unfold d₁; positivity)) hU
    have cH : d₂ * (Real.log h) ^ (2 * H) * U ≤ d₂ * (Real.log h) ^ (2 * max G H) * U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleH (by unfold d₂; positivity)) hU
    push_cast
    have sum : d₁ * (Real.log h) ^ (2 * max G H) * U + d₁ * (Real.log h) ^ (2 * max G H) * U+
        d₂ * (Real.log h) ^ (2 * max G H) * U =
        roundCostFactor s B J G H J₀ * (Real.log h) ^ (2 * max G H) * h ^ σ * v.expense h m (wd x + wd y) q := by
      unfold roundCostFactor d₁ d₂ U
      ring
    simpa only [Layer.maskedCost, Nat.cast_mul, Nat.cast_ofNat] using
      (add_le_add (add_le_add (g₀.trans cG) (g₁.trans cG)) (g₂.trans cH)).trans_eq sum

end Unification.OmegaNetworks.Compression.Rounds.Levels.Current
end
