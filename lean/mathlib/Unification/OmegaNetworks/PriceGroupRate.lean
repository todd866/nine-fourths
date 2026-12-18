-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceShipment

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Transmitting the grouped sheets

The election reads short counters. One additional exchange carries
all block sheets as a single record per host.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "q" => ((d + 1) * n)
local notation "Bin" => D.Binning a H T R θ

abbrev Elected (_ : Bin) := Format.vec (m + a) (Group.Labels n)
abbrev stack (_ : Bin) := Format.vec a (D.Sheet n)
abbrev Bank := Fmt.bank m d b.stack
abbrev Remote := Format.vec m (.vec d b.stack)
abbrev cutoff (_ : Bin) := (H : ℝ) * T / 2

def tagKeys := Group.keys F q n D.count 5 5 (D.relative 1 b.cutoff)
abbrev tagArity (_ : Bin) := Group.arity q n D.count
abbrev tagCap (_ : Bin) := (Group.Parcel d a n D.count).width
abbrev tagDepth (_ : Bin) := m + q
abbrev sheetDepth (_ : Bin) := m + d

def preBank (s : (D.format.pair b.Elected).obj) : b.Bank.obj := fun i =>
  (D.nav s.1 i, fun l j =>
    let t := D.position a b.ha.le l j
    ((s.1.1 i).2 t, D.counter s.1 i t, s.2 ((Match.rowIndex m a).symm (i, l)) j))

private theorem preBank_net :
    Circuit F (D.format.pair b.Elected) b.Bank b.preBank ((D.format.pair b.Elected).width + 2 * b.Bank.width) := by
  let f : b.Bank.pins → (D.format.pair b.Elected).pins
    | (i, .inl h) => .inl (.inl (i, .inl h))
    | (i, .inr (l, j, .inl h)) => .inl (.inl (i, .inr (D.position a b.ha.le l j, h)))
    | (i, .inr (l, j, .inr (.inl h))) => .inl (.inr (i, .inr (.inr (D.position a b.ha.le l j, h))))
    | (i, .inr (l, j, .inr (.inr h))) => .inr ((Match.rowIndex m a).symm (i, l), j, h)
  apply Circuit.project f
  rintro x ⟨i, h|⟨l, j, h|h|h⟩⟩ <;> rfl

def bank (s : D.format.obj) : b.Bank.obj := fun i => (D.nav s i, D.sheet a b.ha 5 H T s i)
def banks (s : D.format.obj) : (b.Bank.pair b.Remote).obj := (b.bank s, Fmt.gather b.stack (b.bank s))

def bankCost (p t : ℕ) :=
  100 * (D.format.width + (D.groupInput a).width + b.Elected.width + b.Bank.width) +
  Group.patchCost m d a n D.count b.tagCap p + Group.cost (m + a) q n D.count +
    gatherCost m d b.stack.width t

variable {u p t : ℕ} {L : Set (Table F)} {I : Type*}

theorem banks_net (hu : 3 ≤ u) (hg : Access F u L b.tagDepth b.tagCap p)
    (hs : Access F u L b.sheetDepth b.stack.width t)
    (ha : b.tagArity ≤ u) (hk : (b.tagKeys : Set _) ⊆ L) (X : I → D.format.obj)
    (recip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1) :
    Computes F u L D.format (b.Bank.pair b.Remote) X (b.banks ∘ X) (fun _ => 1) (b.bankCost p t) := by
  let Y := D.groups a b.ha.le ∘ X
  have prep := Computes.of_map (x := X) (y := Y) (Map.circuit (L := L) hu (D.groups_circuit a b.ha.le))
    (fun _ => rfl)
  have elect := prep.comp (Group.labels_net hu (Nat.sub_pos_of_lt b.ha) hg le_rfl Y recip ha hk)
  let Z := b.bank ∘ X
  have keep := Computes.of_map (x := X) (y := X) (Map.circuit (L := L) hu (Circuit.id F D.format)) (fun _ => rfl)
  have get := (keep.pair hu elect).comp
    (Computes.of_map (y := Z) (Map.circuit hu b.preBank_net) (fun _ => rfl))
  have back := Computes.of_map (x := Z) (y := Z) (Map.circuit (L := L) hu (Circuit.id F b.Bank)) (fun _ => rfl)
  have all := get.comp (back.pair hu (gather_neighbors b.stack hu hs le_rfl Z recip))
  simp only [one_mul] at all
  refine all.mono ?_
  unfold bankCost
  rw [Format.width_pair D.format b.Elected]
  omega

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning
end

/-! # Preparing common navigation data for short lookups -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "M" => D.childM a
local notation "e" => D.childD a 5
local notation "Bin" => D.Binning a H T R θ

abbrev Nav (_ : Bin) := Neighborhood.Rows M e
abbrev Prior (_ : Bin) := Neighborhood.Rows m (d + 1)
abbrev Mask (_ : Bin) := Neighborhood.Mask m ((d + 1) + (n + 1)) e

def prior (s : D.format.obj) : b.Prior.obj := fun v j =>
  let q := (Pattern.tag d).symm j
  if q.1 then v else D.nav s v q.2

omit [Field F] in
theorem prior_self (s : D.format.obj) (v : B m) : b.prior s v (Pattern.tag d (true, 0)) = v := by
  simp [prior]

omit [Field F] in
theorem prior_peer (s : D.format.obj) (v : B m) (j : B d) :
    b.prior s v (Pattern.tag d (false, j)) = D.nav s v j := by simp [prior]

def mask (s : D.format.obj) : b.Mask.obj := Child.mask (b.prior s) (D.binNav a b.ha 5 s)
def links (s : D.format.obj) : (b.Nav.pair b.Mask).obj := (D.binNav a b.ha 5 s, b.mask s)

private theorem prior_net : Circuit F D.format b.Prior b.prior (D.format.width + 34 * b.Prior.width) := by
  have hd : Install.Depends (b.Prior.code ∘ b.prior ∘ D.format.code.symm) 1 := by
    rintro ⟨v, j, i⟩
    obtain ⟨⟨f, k⟩, rfl⟩ := (Pattern.tag d).surjective j
    cases f
    · let t : D.format.pins := .inl (v, .inl (k, i))
      refine ⟨{t}, by simp, fun x y he => ?_⟩
      change (Format.addr m).code (b.prior (D.format.code.symm x) v (Pattern.tag d (false, k))) i =
        (Format.addr m).code (b.prior (D.format.code.symm y) v (Pattern.tag d (false, k))) i
      rw [prior_peer, prior_peer]
      exact (congrFun (D.format.code.apply_symm_apply x) t).trans
        ((he t (by simp)).trans (congrFun (D.format.code.apply_symm_apply y) t).symm)
    · refine ⟨∅, by simp, fun x y _ => ?_⟩
      change (Format.addr m).code (b.prior (D.format.code.symm x) v (Pattern.tag d (true, k))) i =
        (Format.addr m).code (b.prior (D.format.code.symm y) v (Pattern.tag d (true, k))) i
      simp only [prior, Equiv.symm_apply_apply, ite_true]
  exact hd.bnet F

abbrev precision (_ : Bin) := M + 2 ^ ((d + 1) + (n + 1)) + 2 ^ e
def linkCost := 12 * D.format.width + 34 * b.Prior.width + 2 * (D.navCost a e) + 2 ^ M * (100 + b.precision) ^ 40

theorem links_net : Circuit F D.format (b.Nav.pair b.Mask) b.links b.linkCost := by
  have nav : Circuit F D.format b.Nav (D.binNav a b.ha 5) (D.navCost a e) := D.nav_net a b.ha.le false 5
  have hm : M ≤ b.precision := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hp : 2 ^ ((d + 1) + (n + 1)) ≤ b.precision := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hq : 2 ^ e ≤ b.precision := Nat.le_add_left _ _
  obtain ⟨k, hk, hc⟩ := Child.cheap_mask F («m» := m) («e» := n + 1) hm hp hq
  have h : k ≤ 2 ^ M * (100 + b.precision) ^ 40 := (Nat.le_add_left _ _).trans hc
  refine (nav.pair ((b.prior_net.pair nav).comp hk)).mono ?_
  unfold linkCost
  omega

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning
end

/-! # Cost of writing host status and direct adjacency flags -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => b.target.m
local notation "d" => b.target.d
local notation "N" => D.scheme.d + Child.width n 5
local notation "t" => (m + 2 ^ d)
local notation "cost" => D.navCost a d

private theorem small : 2 ^ N ≤ 2 ^ d :=
  Nat.pow_le_pow_right (by decide) (by change N ≤ (N + 1) * 3; omega)

private theorem charge (x : ℕ) (hx : x ≤ (100 + t) ^ 201) : 2 ^ m * x ≤ cost :=
  (Nat.mul_le_mul_left _ hx).trans (Nat.le_add_left _ _)

theorem flags_bound : b.Flags.width ≤ cost := by
  rw [Flags, Format.width_vec, Format.width_pair, Format.width_vec, Format.width_bit, mul_one]
  refine b.charge _ ((show 1 + 2 ^ d ≤ 100 + t by omega).trans ?_)
  exact Nat.le_self_pow (by decide) _

private theorem step_bound : (Neighborhood.Rows m N).width ≤ cost := by
  rw [Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr]
  have hp := Nat.zero_le (2 ^ d)
  refine b.charge _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 201)))
  rw [pow_two]
  exact Nat.mul_le_mul (b.small.trans (by omega)) (by omega)

private theorem step_net : Circuit F D.format (Neighborhood.Rows m N) b.step (100 * cost) := by
  have start := (D.groups_circuit a b.ha.le).comp (Child.fromGroup_circuit F false)
  have walk : Circuit F (Child.Input D.scheme.m D.scheme.d) (Neighborhood.Rows m N) (Child.step n 5)
      ((Child.Input D.scheme.m D.scheme.d).width + 68 * (Neighborhood.Rows m N).width) :=
    Child.step_depends.bnet F
  refine (start.comp walk).mono ?_
  have h := b.step_bound
  unfold Template.navCost Template.groupInput at h ⊢
  omega

private abbrev Adj := Format.vec m (.vec d .bit)
private abbrev Raw := (D.Status a).pair b.Adj
private def pair (x : b.Raw.obj) : b.Flags.obj := fun v => (x.1 v, x.2 v)

private theorem pair_net : Circuit F b.Raw b.Flags b.pair (3 * b.Flags.width) := by
  have h : Circuit F b.Raw b.Flags b.pair (b.Raw.width + 2 * b.Flags.width) := by
    apply Circuit.project (fun (j : b.Flags.pins) => Sum.map (fun i => (j.1, i)) (fun i => (j.1, i)) j.2)
    rintro x ⟨i, j|j⟩ <;> rfl
  have he : b.Raw.width = b.Flags.width := by
    change (Format.pair (.vec m .bit) (.vec m (.vec d .bit))).width = _
    simp only [Flags, Format.width_pair, Format.width_vec, mul_add]
  exact h.mono (by omega)

theorem status_net : Circuit F D.format b.Flags b.status (200 * cost) := by
  have hnav : Circuit F D.format (Neighborhood.Rows m d) (D.binNav a b.ha 5) cost :=
    D.nav_net a b.ha.le false 5
  obtain ⟨s, g, hg⟩ := Child.cheap_coreFlags F (Nat.le_add_right m (2 ^ d)) (Nat.le_add_left (2 ^ d) m)
    (b.small.trans (Nat.le_add_left _ _))
  have hb : s ≤ cost := (le_trans (Nat.le_add_left _ _) hg).trans
    (b.charge _ (Nat.pow_le_pow_right (by positivity) (by decide)))
  have ha := (hnav.pair b.step_net).comp (g.mono hb)
  have hh := ((D.status_net a).pair ha).comp b.pair_net
  have h₁ : (D.Status a).width ≤ b.Flags.width := by
    change (Format.vec m .bit).width ≤ _
    simp only [Flags, Format.width_pair, Format.width_vec]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have h₂ := b.flags_bound
  have h₃ : D.format.width ≤ cost := by unfold navCost; omega
  have eq : b.pair ∘ (fun i => (D.childLive a i,
      Child.coreFlags (D.binNav a b.ha 5 i) (b.step i))) = b.status := by
    funext i v; simp only [Function.comp_apply, pair, status]
  rw [← eq]
  simp only [Function.comp_def] at hh ⊢
  refine hh.mono ?_
  unfold Template.statusCost
  have same : cost = D.navCost a (D.childD a 5) := rfl
  omega

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning
end

/-! # One standardized local lookup per child occurrence -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning
open Coloring Compression.BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "M" => D.childM a
local notation "e" => D.childD a 5
local notation "Bin" => D.Binning a H T R θ
local notation "orig" => Match.rowIndex m (n + 1)
local notation "pre" => Equiv.symm (Match.rowIndex (d + 1) (n + 1))

abbrev View := (b.Bank.pair b.Remote).pair (b.Nav.pair b.Mask)
abbrev Tile (_ : Bin) :=
  Format.pair (.addr (n + 1)) (.pair (.addr a) (.pair (D.Sheet n)
    (.pair (.vec d (D.Sheet n)) (.vec d (.vec (n + 1) (.vec e .bit))))))
abbrev Fields := Format.pair (.addr b.target.ℓ) (.vec b.target.k (.vec b.target.e (Trail.pointer D.scheme 0)))
abbrev Rows (_ : Bin) := Fmt.rows M e a
abbrev Output := b.target.format.pair (Trail.controls D.scheme b.target 0)

def view (r : D.format.obj) : b.View.obj := (b.banks r, b.links r)

def tiles (v : b.View.obj) : (b.Rows b.Tile).obj := fun i =>
  (v.2.1 i, fun l =>
    let j := (orig i).1
    let z := (orig i).2
    (z, l, (v.1.1 j).2 l, fun s => v.1.2 j s l,
      fun s t k => v.2.2 j (pre (Pattern.tag d (true, 0), z)) k (pre (Pattern.tag d (false, s), t))))

def label (v : b.Tile.obj) : B b.target.ℓ :=
  (Parcel.record D.scheme e (Sheet.slots H) b.depth).serial
    (Sheet.record D v.2.2.1 H T b.pos b.depth e v.2.2.2.1
      (fun _ s t => Child.select (v.2.2.2.2 s t)) v.1)

def issue (v : b.Tile.obj) : b.Fields.obj :=
  (b.label v, fun i j => Trail.point D.scheme (b.marked v.2.2.1 v.1 v.2.1 (b.label v) i j))

def deliver (s : (b.Rows b.Fields).obj) : b.Output.obj :=
  (fun i => ((s i).1, fun l => ((s i).2 l).1), fun i l => ((s i).2 l).2)

def result (s : D.format.obj) : b.Output.obj := (b.data s, (b.move s).commands)

omit [Field F] in
private theorem record_congr {v k : ℕ} (sheet : (D.Sheet v).obj) (u : ℕ) (hH : 0 < H)
    (near : B D.scheme.d → (D.Sheet v).obj) (x y : B (v + 1) → B D.scheme.d → B (v + 1) → B k)
    (z : B (v + 1)) (he : ∀ s t, x z s t = y z s t) :
    Sheet.record D sheet H T hH u k near x z = Sheet.record D sheet H T hH u k near y z := by
  funext i
  unfold Sheet.record
  cases h : Sheet.find D sheet u z i with
  | none => rfl
  | some j =>
    have ht := (Sheet.find_spec _ _ _ _ _ _ h).2.1
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change Sheet.target D sheet H T hH u k near x j = Sheet.target D sheet H T hH u k near y j
    funext s
    unfold Sheet.target
    cases (D.scheme.decode (sheet j).1).peer 0 s with
    | none => rfl
    | some t => simp only [ht, he]

private theorem label_eq (r : D.format.obj) (i : B M) (l : B a) :
    b.label ((b.tiles (b.view r) i).2 l) = (b.data r i).2 l := by
  let y := orig i
  let page := D.sheet a b.ha 5 H T r
  let near := fun s => page (D.nav r y.1 s) l
  let nav := D.binNav a b.ha 5 r
  let raw := fun z s t => Child.index nav ((orig).symm (y.1, z)) ((orig).symm (D.nav r y.1 s, t))
  let short := fun (_ : B (n + 1)) s t => Child.select
    (fun k => b.mask r y.1 (pre (Pattern.tag d (true, 0), y.2)) k (pre (Pattern.tag d (false, s), t)))
  have he (s : B d) (t : B (n + 1)) : short y.2 s t = raw y.2 s t := by
    have h := Child.index_eq (b.prior r) nav y.1 (Pattern.tag d (true, 0)) (Pattern.tag d (false, s)) y.2 t
    rw [b.prior_self, b.prior_peer] at h
    exact h.symm
  let code := (Parcel.record D.scheme e (Sheet.slots H) b.depth).serial
  simp only [label, tiles, view, banks, links, bank, Fmt.gather, data, frame, Parcel.encode, childFrame]
  change code (Sheet.record D (page y.1 l) H T b.pos b.depth e near short y.2) =
    code (Sheet.record D (page y.1 l) H T b.pos b.depth e near raw y.2)
  exact congrArg code (record_congr _ _ b.pos _ _ _ _ he)

theorem issued (r : D.format.obj) :
    b.deliver (Fmt.update b.issue (b.tiles (b.view r))) = b.result r := by
  simp only [deliver, Fmt.update, issue, result]
  apply Prod.ext
  · funext i
    exact Prod.ext rfl (funext fun j => b.label_eq r i j)
  · funext i l j s
    let t := (b.tiles (b.view r) i).2 l
    change Trail.point _ (b.marked t.2.2.1 t.1 t.2.1 (b.label t) j s) = _
    rw [show b.label t = _ from b.label_eq r i l]
    simp only [move, Trail.Move.commands, t, tiles, view, banks, bank]

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning
end

/-! # The network computing grouped labels and exterior predecessors -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning
open Coloring Compression.BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "M" => D.childM a
local notation "e" => D.childD a 5
local notation "Bin" => D.Binning a H T R θ
local notation "orig" => Match.rowIndex m (n + 1)
local notation "pre" => Equiv.symm (Match.rowIndex (d + 1) (n + 1))

private theorem tiles_net :
    Circuit F b.View (b.Rows b.Tile) b.tiles (b.View.width + 34 * (b.Rows b.Tile).width) := by
  let X := b.View
  let Y := b.Rows b.Tile
  have h : Install.Depends (Y.code ∘ b.tiles ∘ X.code.symm) 1 := by
    have pin (i : Y.pins) (j : X.pins) (he : ∀ t, Y.code (b.tiles t) i = X.code t j) :
        ∃ s : Finset X.pins, s.card ≤ 1 ∧ ∀ x y, (∀ l ∈ s, x l = y l) →
          (Y.code ∘ b.tiles ∘ X.code.symm) x i = (Y.code ∘ b.tiles ∘ X.code.symm) y i := by
      refine ⟨{j}, by simp, fun x y h => ?_⟩
      simp only [Function.comp_apply, he, Equiv.apply_symm_apply]
      exact h j (by simp)
    rintro ⟨v, h|⟨l, i|j|k|⟨s, t⟩|⟨s, r, k, t⟩⟩⟩
    · exact pin _ (.inr (.inl (v, h))) fun _ => rfl
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact pin _ (.inl (.inl ((orig v).1, .inr (l, k)))) fun _ => rfl
    · exact pin _ (.inl (.inr ((orig v).1, s, l, t))) fun _ => rfl
    · exact pin _ (.inr (.inr ((orig v).1, pre (Pattern.tag d (true, 0), (orig v).2),
        k, pre (Pattern.tag d (false, s), r), t))) fun _ => rfl
  exact h.bnet F

private theorem deliver_net : Circuit F (b.Rows b.Fields) b.Output b.deliver
    ((b.Rows b.Fields).width + 2 * b.Output.width) := by
  let f : b.Output.pins → (b.Rows b.Fields).pins
    | .inl (v, .inl i) => (v, .inl i)
    | .inl (v, .inr (l, j)) => (v, .inr (l, .inl j))
    | .inr (v, l, j) => (v, .inr (l, .inr j))
  apply Circuit.project f
  rintro x (⟨_, _|_⟩|_) <;> rfl

def gate : Table F := weightTable b.issue (fun _ => 1)
def keys := insert b.gate b.tagKeys
def arity := b.tagArity + b.Tile.width + b.Fields.width

theorem card_keys : b.keys.card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Group.card_keys F))

def cost (p t : ℕ) :=
  20 * D.format.width + b.bankCost p t + 4 * b.linkCost + 4 * (b.View.width + 34 * (b.Rows b.Tile).width)
    + updateCost M e a b.Tile b.Fields + 4 * ((b.Rows b.Fields).width + 2 * b.Output.width)

variable {u p t : ℕ} {L : Set (Table F)} {I : Type*}

theorem computes (hu : 3 ≤ u) (hg : Access F u L b.tagDepth b.tagCap p)
    (hs : Access F u L b.sheetDepth b.stack.width t)
    (ha : b.arity ≤ u) (hk : (b.keys : Set _) ⊆ L) (X : I → D.format.obj)
    (recip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1) :
    Computes F u L D.format b.Output X (b.result ∘ X) (fun _ => 1) (b.cost p t) := by
  unfold arity at ha
  have hb := b.banks_net hu hg hs (by omega) (fun _ h => hk (Finset.mem_insert_of_mem h)) X recip
  have ht := Computes.of_map (L := L) (x := X) (y := b.links ∘ X) (Map.circuit hu b.links_net) (fun _ => rfl)
  let Y := b.tiles ∘ b.view ∘ X
  have hi := (hb.pair hu ht).comp
    (Computes.of_map (y := Y) (Map.circuit hu b.tiles_net) (fun _ => rfl))
  have update := computes_update b.issue (fun _ => (1 : F)) hu (by omega)
    (hk (Finset.mem_insert_self _ _)) Y
  have h := (hi.comp update).comp (Computes.of_map (y := b.result ∘ X) (Map.circuit hu b.deliver_net)
    (fun i => b.issued (X i)))
  simp only [Fmt.weight, Function.comp_apply, Finset.prod_const_one, one_mul] at h
  refine h.mono ?_
  unfold cost
  omega

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning
end

/-!
# Uniform bounds for preparing a contraction

The index includes the coefficient field. Charges repeated in each
cell only use the short base. Host addresses and the minimum payload
charged by a routing price are included in the long base.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
open BatchDescent.Phase

structure Case where
  F : Type
  [field : Field F]
  D : Template F
  a : ℕ
  H : ℕ
  T : ℕ
  R : ℕ
  θ : ℝ
  b : D.Binning a H T R θ
  p : Rounds.Contraction.Prices F
  t : ℕ
  hd : D.scheme.d ≤ 4
  hk : D.scheme.k = 0

attribute [instance] Case.field

namespace Case
variable (i : Case)
abbrev m := i.D.scheme.m
abbrev h := i.D.scheme.h
abbrev n := i.h - i.a
abbrev d := i.D.scheme.d
abbrev q := (i.d + 1) * i.n
abbrev short := 1000000 + i.H + 2 ^ i.b.depth + i.D.scheme.ℓ + i.D.count +
  2 ^ i.D.scheme.e + i.h + 2 ^ i.n + i.p.W + i.t
abbrev long := i.short + i.m + i.p.w + i.p.w ^ i.p.power

theorem parts : 2 ≤ i.short ∧ i.H ≤ i.short ∧ 2 ^ i.b.depth ≤ i.short ∧
    i.D.scheme.ℓ ≤ i.short ∧ i.D.count ≤ i.short ∧ 2 ^ i.D.scheme.e ≤ i.short ∧
    i.h ≤ i.short ∧ 2 ^ i.n ≤ i.short ∧ i.p.W ≤ i.short ∧ i.t ≤ i.short := by
  unfold short
  generalize 2 ^ i.b.depth = x, 2 ^ i.D.scheme.e = y, 2 ^ i.n = z
  omega

theorem short_two : 2 ≤ i.short := i.parts.1
theorem short_long : i.short ≤ i.long := by unfold long; omega
theorem long_two : 2 ≤ i.long := i.short_two.trans i.short_long
end Case

abbrev Short := Poly Case.short
abbrev Long := Poly Case.long

def Mixed (j f : Case → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ 2 ^ (j i) * i.long ^ k + 2 ^ (j i + i.h) * i.short ^ k

abbrev Cost := Mixed Case.m
abbrev Row := Mixed (fun _ => 0)

variable {j f g n : Case → ℕ}

theorem Short.long (h : Short f) : Long f := h.grow Case.short_long
theorem short_const (k : ℕ) : Short (fun _ => k) := Poly.const Case.short_two k
theorem long_const (k : ℕ) : Long (fun _ => k) := Poly.const Case.long_two k

namespace Mixed
theorem mono (h : Mixed j f) (hg : ∀ i, g i ≤ f i) : Mixed j g :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hg i).trans (hk i)⟩

theorem add (h : Mixed j f) (h' : Mixed j g) : Mixed j (fun i => f i + g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨max l k + 1, fun i => (Nat.add_le_add (hl i) (hk i)).trans ?_⟩
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.long_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.short_two ..))

theorem mul (h : Mixed j f) (h' : Short g) : Mixed j (fun i => f i * g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'.bound
  refine ⟨l + k, fun i => (Nat.mul_le_mul (hl i) (hk i)).trans ?_⟩
  simp only [add_mul, mul_assoc, pow_add]
  gcongr
  exact i.short_long

theorem left (h : Mixed j f) (h' : Short g) : Mixed j (fun i => g i * f i) :=
  (h.mul h').mono fun _ => le_of_eq (mul_comm ..)

theorem scale (h : Mixed j f) (k : ℕ) : Mixed j (fun i => k * f i) := h.left (short_const k)

theorem long (j : Case → ℕ) (h : Long f) : Mixed j (fun i => 2 ^ (j i) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_right ..)⟩

theorem short (j : Case → ℕ) (h : Short f) : Mixed j (fun i => 2 ^ (j i + i.h) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_left ..)⟩
end Mixed

theorem Long.row (h : Long f) : Row f := by
  simpa only [pow_zero, one_mul] using Mixed.long (fun _ => 0) h

theorem Short.blocks (h : Short f) : Row (fun i => 2 ^ i.h * f i) := by
  simpa only [zero_add] using Mixed.short (fun _ => 0) h

theorem Short.groups (h : Short f) : Row (fun i => 2 ^ i.a * f i) :=
  h.blocks.mono (fun i => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) i.b.ha.le))

theorem Row.hosts (h : Row f) : Cost (fun i => 2 ^ i.m * f i) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun i => ?_⟩
  simpa only [pow_zero, one_mul, zero_add, mul_add, ← mul_assoc, ← pow_add] using Nat.mul_le_mul_left (2 ^ i.m) (hk i)

theorem Row.expand (h : Row f) (h' : Short (fun i => 2 ^ n i)) :
    Cost (fun i => 2 ^ (i.m + n i) * f i) := by
  simpa only [pow_add, mul_assoc] using Row.hosts (h.left h')

theorem Row.cost (h : Row f) : Cost f :=
  h.hosts.mono fun _ => Nat.le_mul_of_pos_left _ (by positivity)

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
end

/-! # The short numerical parameters of a grouped step -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
open BatchDescent.Phase

theorem bins : Short (fun i => i.H) :=
  Poly.of_le Case.short_two fun i => i.parts.2.1

theorem depths : Short (fun i => 2 ^ i.b.depth) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.1

theorem labels : Short (fun i => i.D.scheme.ℓ) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.1

theorem counters : Short (fun i => i.D.count) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.1

theorem spans : Short (fun i => 2 ^ i.D.scheme.e) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.1

theorem height : Short (fun i => i.h) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.2.1

theorem tiles : Short (fun i => 2 ^ i.n) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.2.2.1

theorem weights : Short (fun i => i.p.W) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.2.2.2.1

theorem payload : Short (fun i => i.t) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.2.2.2.2

theorem hosts : Long Case.m := Poly.of_le Case.long_two fun i => by unfold Case.long; omega

theorem threshold : Long (fun i => i.p.w ^ i.p.power) :=
  Poly.of_le Case.long_two fun _ => Nat.le_add_left ..

theorem groupHeight : Short Case.a := height.mono fun i => i.b.ha.le

theorem slots : Short (fun i => 2 ^ i.d) :=
  (short_const (2 ^ 4)).mono fun i => Nat.pow_le_pow_right (by decide) i.hd

theorem stations : Short (fun i => 2 ^ i.D.scheme.k) := by
  refine (short_const 1).mono fun i => ?_
  simp only [i.hk, pow_zero, le_refl]

theorem suffix : Short (fun i => 2 ^ (i.n + 1)) :=
  Poly.exp_add tiles (short_const 2)

theorem path : Short (fun i => 2 ^ i.q) := by
  refine (tiles.pow 5).mono fun i => ?_
  rw [← pow_mul, mul_comm i.n]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.succ_le_succ i.hd))

theorem childSlots : Short (fun i => 2 ^ i.b.target.d) := by
  have hw : Short (fun i => 2 ^ Child.width i.n 5) :=
    suffix.mono (fun i => Nat.pow_le_pow_right (by decide) (min_le_left ..))
  refine (((slots.exp_add hw).exp_add (g := fun _ => 1) (short_const 2)).pow 3).mono fun i => ?_
  rw [← pow_mul]

theorem childHosts : Long (fun i => i.b.target.m) := hosts.add (Short.long suffix.of_exp)

theorem childStations : Short (fun i => 2 ^ i.b.target.k) :=
  (bins.add (short_const 1)).exp_clog

theorem childSpans : Short (fun i => 2 ^ i.b.target.e) :=
  ((depths.exp_add spans).exp_add (short_const 2)).exp_add (short_const 2)

theorem childLabels : Short (fun i => i.b.target.ℓ) := by
  have hk := childStations.of_exp
  have hd := childSlots.of_exp
  have hu := depths.of_exp
  refine (depths.mul (hk.add (labels.add (spans.mul (hd.add (hk.add hu)))))).mono fun i => ?_
  change (Parcel.record i.D.scheme (i.D.childD i.a 5) (Sheet.slots i.H) i.b.depth).width ≤ _
  rw [Parcel.width]

variable {f : Case → ℕ}
theorem Row.children (h : Row f) : Cost (fun i => 2 ^ i.b.target.m * f i) :=
  h.expand suffix

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
end

/-! # Local arities and replicated row widths -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
open Compression.BatchDescent Coloring

theorem sheet : Short (fun i => (i.D.Sheet i.n).width) := by
  refine (tiles.mul (labels.add (counters.add suffix.of_exp))).mono fun i => ?_
  rw [Template.sheet_width]

theorem stack : Row (fun i => i.b.stack.width) :=
  sheet.groups.mono fun i => by rw [Binning.stack, Format.width_vec]

theorem parcel : Row (fun i => i.b.tagCap) := by
  have h := Short.groups (tiles.mul counters)
  refine ((long_const 1).row.add ((Long.row (slots.long.mul (long_const 2))).add h)).mono fun i => ?_
  simp only [Binning.tagCap, Group.Parcel, Group.Flags, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]

theorem patch : Short (fun i => (Group.Patch i.q i.n i.D.count).width) := by
  refine ((short_const 1).add (path.mul ((path.mul (short_const 2)).add (tiles.mul counters)))).mono fun i => ?_
  rw [Group.width_patch]

theorem groupLabels : Short (fun i => (Group.Labels i.n).width) := by
  refine (tiles.mul suffix.of_exp).mono fun i => ?_
  rw [Group.Labels, Format.width_vec, Format.width_addr]

theorem tagArity : Short (fun i => i.b.tagArity) := by
  have hs : Short (fun i => (Group.Summary i.n).width) :=
    (tiles.mul (tiles.of_exp.add (tiles.mul suffix.of_exp))).mono fun i => by rw [Group.width_summary]
  exact ((patch.add hs).add tiles.of_exp).add groupLabels

theorem pointer : Short (fun i => (Trail.pointer i.D.scheme 0).width) := by
  refine ((short_const 1).add ((short_const 0).add (height.add
    (stations.of_exp.add spans.of_exp)))).mono fun i => ?_
  simp only [Trail.pointer, Format.width_pair, Format.width_addr]
  rfl

theorem fields : Short (fun i => i.b.Fields.width) := by
  refine (childLabels.add (childStations.mul (childSpans.mul pointer))).mono fun i => ?_
  rw [Fields, Format.width_pair, Format.width_addr, Format.width_vec, Format.width_vec]

theorem tile : Short (fun i => i.b.Tile.width) := by
  have hf := slots.mul (suffix.mul (childSlots.mul (short_const 1)))
  refine (suffix.of_exp.add (groupHeight.add (sheet.add ((slots.mul sheet).add hf)))).mono fun i => ?_
  simp only [Tile, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_addr (i.D.scheme.h - i.a + 1), Format.width_bit]

theorem arity : Short (fun i => i.b.arity) := (tagArity.add tile).add fields

variable {A B : Case → Format} {f : Case → ℕ}

theorem pair_cost (h : Cost (fun i => (A i).width)) (h' : Cost (fun i => (B i).width)) :
    Cost (fun i => ((A i).pair (B i)).width) :=
  (h.add h').mono fun _ => (Format.width_pair _ _).le

theorem rows (h : Short (fun i => (A i).width)) : Cost (fun i => (i.b.Rows (A i)).width) :=
  (Row.children ((Long.row (childSlots.long.mul childHosts)).add h.groups)).mono
    fun _ => (Fmt.width_rows ..).le

theorem targetFormat : Cost (fun i => i.b.target.format.width) :=
  rows (A := fun i => .addr i.b.target.ℓ) (childLabels.mono fun _ => (Format.width_addr _).le)

theorem format : Cost (fun i => i.D.format.width) := by
  have h : Cost (fun i => i.D.scheme.format.width) := by
    refine (Row.hosts ((Long.row (slots.long.mul hosts)).add labels.blocks)).mono fun i => ?_
    rw [Scheme.format, Fmt.width_rows, Format.width_addr]
  apply pair_cost h
  have flags := Long.row (slots.long.mul (long_const 2))
  refine (Row.hosts ((long_const 2).row.add (flags.add counters.blocks))).mono fun i => ?_
  simp only [Template.header, Group.Flags, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]

theorem bankFmt (h : Row (fun i => (A i).width)) :
    Cost (fun i => (Fmt.bank i.m i.d (A i)).width) := by
  refine (Row.hosts ((Long.row (slots.long.mul hosts)).add h)).mono fun i => ?_
  rw [Fmt.bank, Format.width_vec, Format.width_pair, Format.width_vec, Format.width_addr]

theorem bank : Cost (fun i => i.b.Bank.width) := bankFmt stack

theorem groupInput : Cost (fun i => (i.D.groupInput i.a).width) := bankFmt parcel

theorem remote : Cost (fun i => i.b.Remote.width) :=
  (Row.hosts (stack.left slots)).mono fun i => by rw [Remote, Format.width_vec, Format.width_vec]

theorem output : Cost (fun i => i.b.Output.width) := by
  apply pair_cost targetFormat
  refine (Short.groups (childStations.mul (childSpans.mul pointer))).children.mono fun i => ?_
  rw [Trail.controls, Format.width_vec, Trail.localCommands, Format.width_vec, Format.width_vec, Format.width_vec]

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
end

/-! # Access, patch, and election costs -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
open Coloring

abbrev Case.tagFee (i : Case) := i.p.fee i.b.tagDepth i.b.tagCap
abbrev Case.sheetFee (i : Case) := i.p.fee i.b.sheetDepth i.b.stack.width

variable {j v : Case → ℕ}

theorem fee (hj : Short (fun i => 2 ^ j i)) (hv : Row v) :
    Cost (fun i => i.p.fee (i.m + j i) (v i)) := by
  have h := (Row.expand ((hv.add (long_const 1).row).add threshold.row) hj).left
    ((short_const 1000).mul ((short_const 1).add weights))
  exact h.mono fun i => by rw [Rounds.Contraction.Prices.fee, mul_assoc]

theorem gather (hj : Short (fun i => 2 ^ j i)) (hv : Row v) :
    Cost (fun i => gatherCost i.m (j i) (v i) (i.p.fee (i.m + j i) (v i))) := by
  have hm : Long (fun i => i.m + j i) := hosts.add (Short.long hj.of_exp)
  have hc := ((long_const 100).add ((hm.add ((long_const 3).mul hosts)).add (long_const 1))).pow 200
  have hw := Row.expand ((hm.row.add hv).add (long_const 1).row) hj
  refine ((((fee hj hv).scale 4).add ((Long.row hc).expand hj |>.scale 4)).add
    (hw.scale 1100)).mono fun i => ?_
  rw [gatherCost, mul_assoc 1100]

theorem Short.hostGroups {f : Case → ℕ} (h : Short f) : Cost (fun i => 2 ^ (i.m + i.a) * f i) :=
  h.groups.hosts.mono fun i => by rw [pow_add, mul_assoc]

private theorem patchCost :
    Cost (fun i => Group.patchCost i.m i.d i.a i.n i.D.count i.b.tagCap i.tagFee) := by
  have patches : Cost (fun i => (Group.Patches i.m i.d i.a i.n i.D.count).width) :=
    patch.hostGroups.mono fun i => by rw [Group.Patches, Format.width_vec]
  have loads : Cost (fun i => (Format.vec i.m (.vec i.q (Group.Parcel i.d i.a i.n i.D.count))).width) :=
    (Row.hosts (parcel.left path)).mono fun i => by rw [Format.width_vec, Format.width_vec]
  have cost := Mixed.long Case.m (((long_const 100).add (hosts.add path.long)).pow 220)
  exact (((((groupInput.add patches).add loads).add cost).scale 1000).add (gather path parcel))

private theorem election : Cost (fun i => Group.electionCost (i.m + i.a) i.n) := by
  have hr := Short.hostGroups (((short_const 100).add tiles.of_exp).pow 5)
  have hl : Long Case.n := Short.long tiles.of_exp
  have hc := ((long_const 100).add (hl.add (hl.add (hosts.add groupHeight.long)))).pow 42
  exact (hr.add (Long.row hc).cost).left tiles

private theorem groupCost : Cost (fun i => Group.cost (i.m + i.a) i.q i.n i.D.count) :=
  ((Short.hostGroups ((short_const 1).add tagArity)).scale 100).add (election.scale 4)

theorem bankCost : Cost (fun i => i.b.bankCost i.tagFee i.sheetFee) := by
  have he : Cost (fun i => i.b.Elected.width) :=
    groupLabels.hostGroups.mono fun i => by rw [Elected, Format.width_vec]
  exact ((((((format.add groupInput).add he).add bank).scale 100).add patchCost).add
    groupCost).add (gather slots stack)

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
end

/-! # Host navigation and the grouped-label network -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
open Coloring

private theorem priorSlots : Short (fun i => 2 ^ (i.d + 1)) := slots.exp_add (short_const 2)

private theorem maskSlots : Short (fun i => 2 ^ ((i.d + 1) + (i.n + 1))) := priorSlots.exp_add suffix

theorem prior : Cost (fun i => i.b.Prior.width) :=
  (Mixed.long Case.m (priorSlots.long.mul hosts)).mono (fun i => by
    rw [Prior, Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr])

theorem nav : Cost (fun i => i.b.Nav.width) :=
  (Long.row (childSlots.long.mul childHosts)).children.mono (fun i => by
    rw [Nav, Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr])

theorem mask : Cost (fun i => i.b.Mask.width) := by
  have h := maskSlots.mul (childSlots.mul (maskSlots.mul (short_const 1)))
  refine (Mixed.long Case.m (Short.long h)).mono fun i => ?_
  rw [Mask, Neighborhood.Mask, Format.width_vec, Format.width_vec, Format.width_vec,
    Format.width_vec, Format.width_bit]

theorem view : Cost (fun i => i.b.View.width) :=
  pair_cost (pair_cost bank remote) (pair_cost nav mask)

private theorem childInput : Cost (fun i => (Child.Input i.m i.d).width) := by
  refine (Mixed.long Case.m (slots.long.mul ((long_const 1).add hosts))).mono fun i => ?_
  rw [Child.Input, Format.width_vec, Format.width_vec, Format.width_pair, Format.width_bit, Format.width_addr]

private theorem navCost : Cost (fun i => i.D.navCost i.a i.b.target.d) := by
  have h := ((long_const 100).add (childHosts.add childSlots.long)).pow 201
  exact ((format.add (groupInput.scale 3)).add (childInput.scale 68)).add (Long.row h).children

theorem linkCost : Cost (fun i => i.b.linkCost) := by
  have h := ((long_const 100).add ((childHosts.add maskSlots.long).add childSlots.long)).pow 40
  exact (((format.scale 12).add (prior.scale 34)).add (navCost.scale 2)).add (Long.row h).children

private theorem update : Cost (fun i => updateCost i.b.target.m i.b.target.d i.a i.b.Tile i.b.Fields) :=
  Row.children (((Long.row (childSlots.long.mul childHosts)).scale 4).add
    (Short.groups (((short_const 1).add tile).add fields)))

theorem charge : Cost (fun i => i.b.cost i.tagFee i.sheetFee) := by
  have send := (view.add ((rows tile).scale 34)).scale 4
  have recv := ((rows fields).add (output.scale 2)).scale 4
  exact (((((format.scale 20).add bankCost).add (linkCost.scale 4)).add send).add update).add recv

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
end

/-!
# Payload orders for a child host

Within a contact the old block and span number give a common
pairing key. Each side also displays its own spans in the physical
order of that side's payload bank.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning
open Coloring Packing Compression.BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "S" => D.scheme
local notation "U" => b.target

abbrev suffixBits (_ : D.Binning a H T R θ) := (D.scheme.h - a) + 1
abbrev rowBits (V : Scheme F) := V.h + (V.k + V.e)
abbrev width := max (rowBits S) (rowBits U)

variable (w : ℕ)
local notation "z" => b.suffixBits
local notation "n" => b.width
abbrev Ticket := SpanPlan.header w z n
abbrev Reply (V : Scheme F) := Format.vec V.k (.vec V.e (b.Ticket w))
abbrev Grid (V : Scheme F) (A : Format) := Format.vec V.m (.vec V.h A)
abbrev Replies (V : Scheme F) := Grid V (b.Reply w V)
abbrev Question := Format.pair (.addr D.scheme.ℓ) (.pair (.addr D.scheme.h) (.addr z))

def ordinal {N : ℕ} (V : Scheme F) (hv : rowBits V ≤ N) (s : V.Span) : B N :=
  (V.spanOrd s).castLE (Nat.pow_le_pow_right (by decide) hv)

abbrev left := ordinal S (le_max_left (rowBits S) (rowBits U))
abbrev right := ordinal U (le_max_right (rowBits S) (rowBits U))

def border (V : Scheme F) (l : B V.ℓ) (t : B V.k) (q : B V.e) :=
  if (V.decode l).peer t q = none then (V.decode l).width t q else 0

def putLen (w j : ℕ) : B w := if h : j < 2 ^ w then ⟨j, h⟩ else 0

def send (v : b.Question.obj) : (b.Reply w S).obj := fun t q =>
  (v.2.2, putLen w (border S v.1 t q), b.left ((0, v.2.1, t), q))

def take (v : b.Fields.obj) : (b.Reply w U).obj := fun t q =>
  let s := (v.2 t q).2.2
  (0, putLen w (border U v.1 t q), b.left (Trail.locate 0 s))

def split (t : B D.scheme.h) : B a × B (D.scheme.h - a) :=
  let j := splitCell a b.ha.le ((cellIndex _).symm t)
  (cellIndex _ j.1, cellIndex _ j.2)

omit [Field F] in
theorem position_split (t : B D.scheme.h) : D.position a b.ha.le (b.split t).1 (b.split t).2 = t := by
  simp [split, position]

omit [Field F] in
theorem split_position (i : B a) (j : B (D.scheme.h - a)) : b.split (D.position a b.ha.le i j) = (i, j) := by
  simp [split, position]

def ask (x : b.Bank.obj) : (Grid S b.Question).obj := fun v l =>
  let j := b.split l
  let c := (x v).2 j.1 j.2
  (c.1, l, c.2.2)

def respond (x : b.Output.obj) : (Grid U b.Fields).obj := fun v l => ((x.1 v).2 l, x.2 v l)

def line (V : Scheme F) (s : (b.Replies w V).obj) : SpanPlan.Entries V.m w z n := fun v j =>
  if h : j.val < 2 ^ rowBits V then
    let i := V.spanItem v ⟨j.val, h⟩
    s v i.1.2.1 i.1.2.2 i.2
  else (0, 0, 0)

abbrev sources (r : D.format.obj) := b.line w S (fun v l => b.send w (b.ask (b.bank r) v l))
abbrev targets (r : D.format.obj) := b.line w U (fun v l => b.take w (b.respond (b.result r) v l))
abbrev child := Match.rowIndex D.scheme.m z
def peer (i : B (D.scheme.m + z)) := (Match.rowIndex b.target.m z).symm (i, 0)
abbrev Script := Payload.Script D.scheme.m b.target.m z w n
def script (r : D.format.obj) : (b.Script w).obj := SpanPlan.emit b.peer (b.sources w r, b.targets w r)

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning
end

/-! # Computing both sides of a span transfer with two local tables -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning
open Coloring Packing Compression.BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "S" => D.scheme
local notation "U" => b.target

variable (w : ℕ)
local notation "z" => b.suffixBits
local notation "n" => b.width

abbrev Input := (b.Bank.pair b.Remote).pair b.Output
abbrev Jobs := (Grid S b.Question).pair (Grid U b.Fields)
abbrev Posted := (b.Replies w S).pair (b.Replies w U)
abbrev Lines (V : Scheme F) := Format.vec V.m (SpanPlan.entries w z n)
abbrev Both := (b.Lines w S).pair (b.Lines w U)

def jobs (s : b.Input.obj) : b.Jobs.obj := (b.ask s.1.1, b.respond s.2)

private theorem jobs_net : Circuit F b.Input b.Jobs b.jobs (b.Input.width + 34 * b.Jobs.width) := by
  apply Window.Tile.project_const
  rintro (⟨i, j, h|h|h⟩ | ⟨i, j, h|h⟩)
  · exact .inl ⟨.inl (.inl (i, .inr ((b.split j).1, (b.split j).2, .inl h))), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr D.scheme.h).code j h, fun _ => rfl⟩
  · exact .inl ⟨.inl (.inl (i, .inr ((b.split j).1, (b.split j).2, .inr (.inr h)))), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl (i, .inr (j, h))), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (i, j, h)), fun _ => rfl⟩

private theorem line_net (V : Scheme F) :
    Circuit F (b.Replies w V) (b.Lines w V) (b.line w V)
      ((b.Replies w V).width + 34 * (b.Lines w V).width) := by
  apply Window.Tile.project_const
  rintro ⟨i, j, h⟩
  by_cases hj : j.val < 2 ^ rowBits V
  · let q := V.spanItem i ⟨j.val, hj⟩
    refine .inl ⟨(i, q.1.2.1, q.1.2.2, q.2, h), fun x => ?_⟩
    change (b.Ticket w).code (b.line w V x i j) h = _
    rw [line, dite_eq_left hj]
    rfl
  · refine .inr ⟨(b.Ticket w).code (0, 0, 0) h, fun x => ?_⟩
    change (b.Ticket w).code (b.line w V x i j) h = _
    rw [line, dite_eq_right hj]

def sendGate : Table F := weightTable (b.send w) (fun _ => 1)
def takeGate : Table F := weightTable (b.take w) (fun _ => 1)
def programKeys := insert (b.sendGate w) (insert (b.takeGate w) b.keys)

theorem few : (b.programKeys w).card ≤ 5 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ b.card_keys)))

def sendArity := b.Question.width + (b.Reply w S).width
def takeArity := b.Fields.width + (b.Reply w U).width
def programArity := 3 + b.arity + b.sendArity w + b.takeArity w

def answer (x : b.Jobs.obj) : (b.Posted w).obj :=
  (fun i j => b.send w (x.1 i j), fun i j => b.take w (x.2 i j))

def work := 2 ^ D.scheme.m * (2 ^ D.scheme.h * (1 + b.sendArity w)) + 2 ^ b.target.m * (2 ^ b.target.h * (1 + b.takeArity w))

variable {u p t : ℕ} {L : Set (Table F)}
  (ha : b.programArity w ≤ u) (hk : (b.programKeys w : Set _) ⊆ L)

include ha hk in
private theorem answers : Map F u L b.Jobs (b.Posted w) (b.answer w) (b.work w) := by
  have hs : Map F u L b.Question (b.Reply w S) (b.send w) (1 + b.sendArity w) := by
    rw [sendArity, ← add_assoc]
    exact Kernel.lookup (by unfold programArity sendArity at ha; omega) (hk (Finset.mem_insert_self _ _))
  have ht : Map F u L b.Fields (b.Reply w U) (b.take w) (1 + b.takeArity w) := by
    rw [takeArity, ← add_assoc]
    exact Kernel.lookup (by unfold programArity takeArity at ha; omega)
      (hk (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  exact (Map.vec _ fun _ : B D.scheme.m => Map.vec _ fun _ : B D.scheme.h => hs).par
    (Map.vec _ fun _ : B b.target.m => Map.vec _ fun _ : B b.target.h => ht)

def issueCost :=
  4 * (b.Input.width + 34 * b.Jobs.width) + b.work w +
    4 * ((b.Posted w).width + 34 * (b.Both w).width) +
    4 * SpanPlan.emitCost D.scheme.m b.target.m w z n

def programCost (p t : ℕ) :=
  20 * D.format.width + b.bankCost p t + b.cost p t +
    24 * b.Input.width + 8 * b.target.format.width + b.issueCost w

private def compile : b.Input.obj → (b.Script w).obj :=
  SpanPlan.emit b.peer ∘ (Prod.map (b.line w S) (b.line w U) ∘ (b.answer w ∘ b.jobs))

private theorem compile_eq (r : D.format.obj) :
    b.compile w (b.banks r, b.result r) = b.script w r := by
  simp only [compile, Function.comp_apply, answer, jobs, banks, Prod.map, script, sources, targets]

include ha hk in
private theorem compile_net (hu : 3 ≤ u) :
    Map F u L b.Input (b.Script w) (b.compile w) (b.issueCost w) := by
  have both : Circuit F (b.Posted w) (b.Both w) (Prod.map (b.line w S) (b.line w U))
      ((b.Posted w).width + 34 * (b.Both w).width) := by
    refine ((b.line_net w S).par (b.line_net w U)).mono ?_
    unfold Posted Both
    simp only [Format.width_pair]
    omega
  exact (((Map.circuit hu b.jobs_net).comp (b.answers w ha hk)).comp (Map.circuit hu both)).comp
    (Map.circuit hu (SpanPlan.emit_net (w := w) («n» := n) b.peer F))

private theorem pair_keep {I : Type*} {X Y Z C Q : Format}
    {x : I → X.obj} {y : I → Y.obj} {z' : I → Z.obj} {c : I → C.obj} {q : I → Q.obj}
    {f : (Y.pair (Z.pair C)).obj → Q.obj} {j k l : ℕ}
    (hu : 3 ≤ u) (hy : Computes F u L X Y x y (fun _ => 1) j)
    (hz : Computes F u L X (Z.pair C) x (fun i => (z' i, c i)) (fun _ => 1) k)
    (hf : Map F u L (Y.pair (Z.pair C)) Q f l) (he : ∀ i, f (y i, z' i, c i) = q i) :
    Computes F u L X (Z.pair Q) x (fun i => (z' i, q i)) (fun _ => 1)
      (20 * X.width + j + k + 24 * (Y.pair (Z.pair C)).width + 8 * Z.width + l) := by
  let A := Y.pair (Z.pair C)
  let s i := (y i, z' i, c i)
  have pr : Circuit F A Z (fun x => x.2.1) (A.width + 2 * Z.width) :=
    Circuit.project (fun i => .inr (.inl i)) (fun _ _ => rfl)
  have keep := Computes.of_map (L := L) (x := s) (y := z') (Map.circuit hu pr) (fun _ => rfl)
  have send := Computes.of_map (x := s) (y := q) hf he
  have hh := (hy.pair hu hz).comp (keep.pair hu send)
  simp only [one_mul] at hh
  refine hh.mono ?_
  unfold A
  omega

include ha hk in
theorem programs {I : Type*} (hg : Access F u L b.tagDepth b.tagCap p)
    (hs : Access F u L b.sheetDepth b.stack.width t)
    (X : I → D.format.obj) (hr : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1) :
    Computes F u L D.format (b.target.format.pair (b.Script w)) X
      (fun i => (b.data (X i), b.script w (X i))) (fun _ => 1) (b.programCost w p t) := by
  have hu : 3 ≤ u := by unfold programArity at ha; omega
  have hw : b.arity ≤ u := by unfold programArity at ha; omega
  have hl : (b.keys : Set _) ⊆ L := fun _ h => hk (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hb := b.banks_net hu hg hs (by unfold arity at hw; omega) (fun _ h => hl (Finset.mem_insert_of_mem h)) X hr
  have hc := b.computes hu hg hs hw hl X hr
  exact pair_keep (Z := b.target.format) (C := Trail.controls D.scheme b.target 0)
    (z' := b.data ∘ X) (c := fun i => (b.move (X i)).commands)
    hu hb hc (b.compile_net w ha hk hu) (fun i => b.compile_eq w (X i))

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning
end

/-! # Widths for transfer commands at the source and destination -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
open Coloring
abbrev Case.w (i : Case) := i.t + 1

theorem length : Short Case.w := payload.add (short_const 1)

theorem oldCount : Short (fun i => 2 ^ (i.D.scheme.k + i.D.scheme.e)) := stations.exp_add spans

theorem newCount : Short (fun i => 2 ^ (i.b.target.k + i.b.target.e)) := childStations.exp_add childSpans

theorem width : Short (fun i => i.b.width) := by
  refine ((height.add oldCount.of_exp).add (groupHeight.add newCount.of_exp)).mono fun i => ?_
  exact max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem widthPow : Row (fun i => 2 ^ i.b.width) := by
  refine (oldCount.blocks.add newCount.groups).mono fun i => ?_
  change 2 ^ max (i.h + _) (i.a + _) ≤ _
  rw [← pow_add, ← pow_add]
  rcases le_total (rowBits i.D.scheme) (rowBits i.b.target) with h | h
  · exact (congrArg (2^·) (max_eq_right h)).le.trans (Nat.le_add_left ..)
  · exact (congrArg (2^·) (max_eq_left h)).le.trans (Nat.le_add_right ..)

theorem ticket : Short (fun i => (i.b.Ticket i.w).width) := by
  refine (suffix.of_exp.add (length.add width)).mono fun i => ?_
  rw [Ticket, SpanPlan.header, Format.width_pair, Format.width_pair,
    Format.width_addr, Format.width_addr, Format.width_addr]

theorem question : Short (fun i => i.b.Question.width) := by
  refine (labels.add (height.add suffix.of_exp)).mono fun i => ?_
  rw [Question, Format.width_pair, Format.width_pair, Format.width_addr, Format.width_addr, Format.width_addr]

variable {V : (i : Case) → Scheme i.F}

private theorem reply (h : Short (fun i => 2 ^ ((V i).k + (V i).e))) :
    Short (fun i => (i.b.Reply i.w (V i)).width) := by
  refine (h.mul ticket).mono fun i => ?_
  rw [Reply, Format.width_vec, Format.width_vec, pow_add, mul_assoc]

theorem sendArity : Short (fun i => i.b.sendArity i.w) := question.add (reply oldCount)
theorem takeArity : Short (fun i => i.b.takeArity i.w) := fields.add (reply newCount)

theorem programArity : Short (fun i => i.b.programArity i.w) :=
  (((short_const 3).add arity).add sendArity).add takeArity

theorem input : Cost (fun i => i.b.Input.width) := pair_cost (pair_cost bank remote) output

variable {A : Case → Format}

private theorem source (h : Short (fun i => (A i).width)) :
    Cost (fun i => (Grid i.D.scheme (A i)).width) :=
  h.blocks.hosts.mono fun i => by rw [Grid, Format.width_vec, Format.width_vec]

private theorem dest (h : Short (fun i => (A i).width)) :
    Cost (fun i => (Grid i.b.target (A i)).width) :=
  h.groups.children.mono fun i => by rw [Grid, Format.width_vec, Format.width_vec]

theorem jobs : Cost (fun i => i.b.Jobs.width) := pair_cost (source question) (dest fields)

theorem posted : Cost (fun i => (i.b.Posted i.w).width) :=
  pair_cost (source (reply oldCount)) (dest (reply newCount))

theorem both : Cost (fun i => (i.b.Both i.w).width) := by
  have h : Row (fun i => (SpanPlan.entries i.w i.b.suffixBits i.b.width).width) :=
    (widthPow.mul ticket).mono fun i => by rw [SpanPlan.entries, Format.width_vec]
  exact pair_cost (h.hosts.mono fun i => by rw [Lines, Format.width_vec])
    (h.children.mono fun i => by rw [Lines, Format.width_vec])

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
end

/-! # Total cost of the controller for a grouped span transfer -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate

theorem work : Cost (fun i => i.b.work i.w) :=
  (Short.blocks ((short_const 1).add sendArity)).hosts.add
    (Short.groups ((short_const 1).add takeArity)).children

theorem emitCost : Cost (fun i => SpanPlan.emitCost i.m i.b.target.m i.w i.b.suffixBits i.b.width) := by
  have hp : Short (fun i => i.b.suffixBits) := suffix.of_exp
  have he : Row (fun i => 2 ^ (i.b.width + i.b.suffixBits)) :=
    (widthPow.mul suffix).mono fun i => (pow_add ..).le
  have hc := ((short_const 100).add ((((short_const 2).mul width).add hp).add length)).pow 140
  have hrow := ((he.mul hc).add (((Long.row (Short.long (length.add (suffix.mul length)))).add
    (widthPow.mul (hp.add ((short_const 3).mul length)))).scale 35))
  have haddr := (Long.row (childHosts.add hp.long)).expand suffix
  refine (((Row.hosts hrow).add (Row.children hrow)).add (haddr.scale 34)).mono fun i => ?_
  rw [SpanPlan.emit_price, add_mul, mul_assoc 34]

theorem issueCost : Cost (fun i => i.b.issueCost i.w) :=
  (((((input.add (jobs.scale 34)).scale 4).add work).add
    ((posted.add (both.scale 34)).scale 4)).add (emitCost.scale 4))

theorem programCost : Cost (fun i => i.b.programCost i.w i.tagFee i.sheetFee) :=
  (((((format.scale 20).add bankCost).add charge).add (input.scale 24)).add
    (targetFormat.scale 8)).add issueCost

/-- One exponent works simultaneously for both bounds and all fields. -/
theorem uniform : ∃ k : ℕ, ∀ i : Case,
    i.b.programArity i.w ≤ i.short ^ k ∧
    i.b.programCost i.w i.tagFee i.sheetFee ≤ 2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k := by
  obtain ⟨j, hj⟩ := programArity.bound
  obtain ⟨k, hk⟩ := programCost
  refine ⟨max j k, fun i => ?_⟩
  have hs : 0 < i.short := lt_of_lt_of_le (by decide) i.short_two
  have hl := hs.trans_le i.short_long
  exact ⟨(hj i).trans (Nat.pow_le_pow_right hs (le_max_left ..)), (hk i).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_right ..)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (le_max_right ..))))⟩

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
end

/-!
# Preparation including shipment

The coefficient of the exterior-bit count involves only the routing
price and the payload depths.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate

namespace Case
variable (i : Case)

abbrev bitBase := 1000 + i.p.W + i.t + i.t
private def lengths := i.bitBase + i.b.suffixBits + (i.t + 1) + i.b.width
private def address := i.lengths + i.m + i.b.target.m + i.p.w + i.p.w ^ i.p.power

private def setup (K : ℕ) :=
  i.b.programCost i.w i.tagFee i.sheetFee + 4 * i.b.target.format.width +
    (2 ^ i.m + 2 ^ i.b.target.m) * (2 ^ i.b.suffixBits * (i.address ^ K + 2 ^ i.b.width * i.lengths ^ K) + i.bitBase ^ K)

theorem bitBase_two : 2 ≤ i.bitBase := by unfold bitBase; omega
end Case

theorem bitBase : Short Case.bitBase :=
  (((short_const 1000).add weights).add payload).add payload

private theorem lengths : Short Case.lengths := ((bitBase.add suffix.of_exp).add length).add width

private theorem address : Long Case.address := by
  have w : Long (fun i => i.p.w) :=
    BatchDescent.Phase.Poly.of_le Case.long_two fun i => by unfold Case.long; omega
  exact (((lengths.long.add hosts).add childHosts).add w).add threshold

private theorem setup (K : ℕ) : Cost (fun i => i.setup K) := by
  have hrow := (((Long.row (address.pow K)).add (widthPow.mul (lengths.pow K))).left suffix).add
    (Long.row (bitBase.long.pow K))
  refine ((programCost.add (targetFormat.scale 4)).add
    ((Row.hosts hrow).add (Row.children hrow))).mono fun i => ?_
  rw [Case.setup, add_mul]

theorem total : ∃ k : ℕ, ∀ (i : Case) (N : ℕ),
    i.b.programArity i.w ≤ i.short ^ k ∧
    i.b.programCost i.w i.tagFee i.sheetFee + i.p.shipment i.b.target.format.width
      i.m (2 ^ i.m + N) i.t i.b.target.m (2 ^ i.b.target.m + N) i.t i.b.suffixBits i.w i.b.width ≤
    2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k + N * i.bitBase ^ k := by
  obtain ⟨K, hK⟩ := Rounds.Contraction.Prices.shipment_le
  obtain ⟨s, hs⟩ := setup K
  obtain ⟨a, ha⟩ := programArity.bound
  let k := max a (max s (K + 1))
  refine ⟨k, fun i N => ?_⟩
  have hpos : 0 < i.short := lt_of_lt_of_le (by decide) i.short_two
  have hl := hpos.trans_le i.short_long
  have hb : 0 < i.bitBase := lt_of_lt_of_le (by decide) i.bitBase_two
  refine ⟨(ha i).trans (Nat.pow_le_pow_right hpos (le_max_left ..)), ?_⟩
  have h := hK i.F i.p i.b.target.format.width
    i.m (2 ^ i.m + N) i.t i.b.target.m (2 ^ i.b.target.m + N) i.t i.b.suffixBits i.w i.b.width
  have hmix : i.setup K ≤ 2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k := by
    have he : s ≤ k := (le_max_left ..).trans (le_max_right ..)
    exact (hs i).trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl he))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos he)))
  have hbit : i.bitBase ^ K * 2 ≤ i.bitBase ^ k := calc
    _ ≤ i.bitBase ^ K * i.bitBase := Nat.mul_le_mul_left _ i.bitBase_two
    _ = i.bitBase ^ (K + 1) := (pow_succ ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hb ((le_max_right ..).trans (le_max_right ..))
  calc
    _ ≤ i.b.programCost i.w i.tagFee i.sheetFee + (4 * i.b.target.format.width +
        (2 ^ i.m + 2 ^ i.b.target.m) * 2 ^ i.b.suffixBits * (i.address ^ K + 2 ^ i.b.width * i.lengths ^ K) +
        ((2 ^ i.m + N) + (2 ^ i.b.target.m + N)) * i.bitBase ^ K) := Nat.add_le_add_left h _
    _ = i.setup K + N * (i.bitBase ^ K * 2) := by unfold Case.setup; ring
    _ ≤ _ := Nat.add_le_add hmix (Nat.mul_le_mul_left N hbit)

end Unification.OmegaNetworks.Compression.Assembly.Template.Binning.Rate
end

/-! # Checking the two orders on active exterior spans -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Binning
open Coloring Packing Compression.BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "S" => D.scheme
local notation "U" => b.target
variable {w : ℕ} (V : Scheme F)

theorem line_at (h : rowBits V ≤ b.width) (t : (b.Replies w V).obj) (s : V.Span) :
    b.line w V t s.1.1 (ordinal V h s) = t s.1.1 s.1.2.1 s.1.2.2 s.2 := by
  have e : (ordinal V h s).val < 2 ^ rowBits V := (V.spanOrd s).isLt
  rw [line, dite_eq_left e, show (⟨(ordinal V h s).val, e⟩ : B (rowBits V)) = V.spanOrd s from rfl, V.spanItem_spanOrd]

theorem line_cover (h : rowBits V ≤ b.width) (t : (b.Replies w V).obj) (v : B V.m) (j : B b.width)
    (hj : 0 < (b.line w V t v j).2.1.val) : ∃ s, s.1.1 = v ∧ ordinal V h s = j := by
  unfold line at hj
  split at hj
  · rename_i hi
    refine ⟨V.spanItem v ⟨j.val, hi⟩, rfl, ?_⟩
    unfold ordinal
    rw [V.spanOrd_spanItem]
    rfl
  · exact (lt_irrefl _ hj).elim

omit [Field F] in
theorem border_eq (r : V.format.obj) (s : V.Span) :
    border V ((r s.1.1).2 s.1.2.1) s.1.2.2 s.2 = V.borderLen r s := by
  simp only [border, Scheme.borderLen, Scheme.width, Scheme.pattern, Scheme.peer, Option.map_eq_none_iff]

omit [Field F] in
private theorem put_at {r : V.format.obj} {k l : ℕ} (hf : V.Fits r l k) (h : k < w) (s : V.Span) :
    (putLen w (V.borderLen r s)).val = V.borderLen r s := by
  have ht := ((V.border_le r s).trans (hf.2 _)).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  rw [putLen, dite_eq_left ht]

variable (r : D.format.obj)

def channel (s : (S).Span) := (b.ask (b.bank r) s.1.1 s.1.2.1).2.2

theorem source_at (s : (S).Span) :
    b.sources w r s.1.1 (b.left s) = (b.channel r s, putLen w ((S).borderLen r.1 s), b.left s) := by
  rw [sources, left, b.line_at]
  unfold send channel
  have hx : (b.ask (b.bank r) s.1.1 s.1.2.1).1 = (r.1 s.1.1).2 s.1.2.1 := by
    simp only [ask, bank, sheet, b.position_split]
  rw [hx, border_eq]
  rfl

theorem target_at (s : (U).Span) :
    b.targets w r s.1.1 (b.right s) = (0, putLen w ((U).borderLen (b.data r) s),
      b.left (Trail.locate 0 (Trail.point D.scheme ((b.move r).read s)).2.2)) := by
  rw [targets, right, b.line_at]
  change (0, putLen _ (border _ _ _ _), _) = _
  rw [← border_eq]
  rfl

namespace Trial
variable {b r} {x y : Wire} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
    {L : ℝ} (t : b.Trial p L)
local notation "old" => p.pres.boundary
local notation "new" => t.order.boundary

def shift (s : (S).Span) : (U).Span :=
  if h : ∃ i, (old i).val.1 = s then (new h.choose).val.1 else ((0, 0, 0), 0)

theorem shifted (i : slots x ⊕ slots y) : t.shift (old i).val.1 = (new i).val.1 := by
  have h : ∃ j, (old j).val.1 = (old i).val.1 := ⟨i, rfl⟩
  rw [shift, dite_eq_left h]
  exact t.follows.same h.choose_spec

theorem channel_eq (i : slots x ⊕ slots y) : b.channel r (old i).val.1 = (b.child (new i).val.1.1.1).2 := by
  have hv : (old i).val.1.1 = p.pres.vertex (portEnd P.diagram i) := by
    cases i
    · exact p.pres.end_station _
    · exact p.pres.end_station _
  rw [t.outer_span]
  change (b.ask (b.bank r) _ _).2.2 = (b.child (t.plan.addr (portEnd P.diagram i)).1).2
  rw [hv, Presents.Plan.given (ha := b.ha)]
  simp only [ask, bank, b.split_position, child, Presents.Plan.addr, Presents.Plan.cell_parts, Equiv.apply_symm_apply]
  exact t.plan.row_interval _

theorem return_order (i : slots x ⊕ slots y) :
    b.left (Trail.locate 0 (Trail.point D.scheme ((b.move r).read (new i).val.1)).2.2) =
      b.left (old i).val.1 := by
  obtain ⟨s, he, hp⟩ := Option.map_eq_some_iff.mp (t.follows.mapped i).1
  rw [he, ← hp]
  rfl

theorem spec {V k V' k' : ℕ} (hx : D.scheme.Fits r.1 V k) (hy : b.target.Fits (b.data r) V' k')
    (hw : k < w) (hw' : k' < w) :
    SpanPlan.Spec p.pres t.order b.child t.shift (fun _ => 0) b.left (b.right ∘ t.shift)
      (b.sources w r) (b.targets w r) where
  parent s hs := by
    obtain ⟨i, rfl⟩ := (p.pres.border_pos _).mp hs
    rw [t.shifted]
    exact t.ancestor_owner i
  bits i := ⟨(t.shifted i).symm, (t.follows.mapped i).2.2.trans (Nat.zero_add _).symm⟩
  ordered _ _ _ _ _ h := h
  merged _ _ _ _ _ h := Or.inl h
  source s hs := by
    obtain ⟨i, rfl⟩ := (p.pres.border_pos _).mp hs
    rw [source_at, t.shifted]
    exact ⟨t.channel_eq i, put_at _ hx hw _, rfl⟩
  target s hs := by
    obtain ⟨i, rfl⟩ := (p.pres.border_pos _).mp hs
    rw [Function.comp_apply, t.shifted, target_at]
    refine ⟨rfl, (put_at _ hy hw' _).trans ?_, t.return_order i⟩
    rw [Scheme.len_at, Scheme.len_at]
    exact (t.follows.mapped i).2.1
  sourceCover v j hj := by
    obtain ⟨s, rfl, rfl⟩ := b.line_cover S (le_max_left ..) _ v j hj
    refine ⟨s, ?_, rfl, rfl⟩
    change 0 < (b.sources _ _ _ (b.left _)).2.1.val at hj
    rw [source_at] at hj
    exact hj.trans_eq (put_at _ hx hw s)
  targetCover v j hj := by
    obtain ⟨s, rfl, rfl⟩ := b.line_cover U (le_max_right ..) _ v j hj
    change 0 < (b.targets _ _ _ (b.right _)).2.1.val at hj
    rw [target_at] at hj
    obtain ⟨i, rfl⟩ := (t.order.border_pos s).mp (hj.trans_eq (put_at _ hy hw' s))
    refine ⟨(old i).val.1, (p.pres.border_pos _).mpr ⟨i, rfl⟩, ?_, ?_⟩
    · rw [t.shifted]
    · rw [Function.comp_apply, t.shifted]

end Trial
end Unification.OmegaNetworks.Compression.Assembly.Template.Binning
end

/-! # Carrying the payload while grouping a layer -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Layer
open Assembly Coloring Packing

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)
    (t : ∀ i, b.Trial (P.presents i) L) (W : Contraction.Prices F)

local notation "m" => P.template.scheme.m
local notation "m'" => b.target.m
local notation "w" => (P.height + 1)
local notation "r" => (P.template.scheme.h - a)

def groupCost :=
  b.programCost w (W.fee b.tagDepth b.tagCap) (W.fee b.sheetDepth b.stack.width) +
    W.shipment b.target.format.width m P.volume P.height m' (P.groupedVolume b) P.height
      b.suffixBits w b.width

private theorem room (size : m + 5 * r + P.height + 4 ≤ W.w) :
    2 ^ b.suffixBits * ((max P.height P.height + 1) * (2 ^ m + 2 ^ m')) < 2 ^ W.w := by
  have hm : m ≤ m' := Nat.le_add_right ..
  have hq : P.height + 1 ≤ 2 ^ P.height := Nat.lt_two_pow_self
  rw [max_self]
  calc
    _ ≤ 2 ^ b.suffixBits * (2 ^ P.height * (2 ^ m' + 2 ^ m')) := by gcongr
    _ = 2 ^ (b.suffixBits + P.height + (m' + 1)) := by rw [pow_add, pow_add, pow_succ]; ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by
      change r + 1 + P.height + (m + (r + 1) + 1) < _; omega)

theorem grouped_compute (q : ℕ) (hd : P.template.scheme.d ≤ 4) (hm : 1 ≤ m)
    (size : m + 5 * r + P.height + 4 ≤ W.w) :
    Computes F (b.programArity w) (b.programKeys w) P.snapshot.port (P.grouped b t q).port
      (fun i : P.State × Val x × Val y => P.snapshot.encode i.1 i.2.1 i.2.2)
      (fun i => (P.grouped b t q).encode i.1 i.2.1 i.2.2) (fun _ => 1) (P.groupCost b W) := by
  have ok (i : P.State) : (P.presents i).pres.Supplies (t i).order (P.fits i) ((t i).fits (P.fits i))
      (b.script w (P.data i)) := by
    have hx := P.fits i
    have hy := (t i).fits hx
    have hl := Nat.lt_succ_self P.height
    have h := ((t i).spec hx hy hl hl).supplies hx hy hl hl
    simp only [Template.Binning.child, Equiv.symm_apply_apply] at h
    exact h
  let u := b.programArity w
  let L : Set (Table F) := b.programKeys w
  have hu : 3 ≤ u := by unfold u Template.Binning.programArity; omega
  have hs : b.tagDepth ≤ W.w := by
    have hj := Nat.mul_le_mul_right r (show P.template.scheme.d + 1 ≤ 5 by omega)
    unfold Template.Binning.tagDepth
    omega
  have hc : b.sheetDepth ≤ W.w := by unfold Template.Binning.sheetDepth; omega
  have send := W.access (L := L) hu (hm.trans (Nat.le_add_right ..)) hs b.tagCap
  have take := W.access (L := L) hu (hm.trans (Nat.le_add_right ..)) hc b.stack.width
  have h := b.programs w le_rfl (Set.Subset.rfl : L ⊆ L) send take P.data (fun i => (P.presents i).reciprocal)
  let X := P.State × Val x × Val y
  let src (i : X) := (P.snapshot.encode i.1 i.2.1 i.2.2).2
  let dst (i : X) := ((P.grouped b t q).encode i.1 i.2.1 i.2.2).2
  have move := W.ship (f := src) (g := dst) hu hm (hm.trans (Nat.le_add_right ..))
    (P.room b W size) (h.restrict (fun i : X => i.1)) (fun i v => (ok i.1).carries _ _ v)
  exact move

theorem grouped_transfer (q : ℕ) (hd : P.template.scheme.d ≤ 4) (hm : 1 ≤ m)
    (size : m + 5 * r + P.height + 4 ≤ W.w) :
    Transforms F (b.programArity w) (b.programKeys w) P.snapshot (P.grouped b t q) (P.groupCost b W) := by
  exact Transforms.deterministic (fun i => i) (fun i => ((t i).eval q).symm)
    (P.grouped_compute b t W q hd hm size)

end Unification.OmegaNetworks.Compression.Rounds.Layer
end

/-! # The transfer budget also covers carrying direct adjacency flags -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Layer
open Assembly Coloring Packing
open Template.Binning

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ) (W : Contraction.Prices F)

private theorem core_budget {D : Template F} (b : D.Binning a H T R θ) (w p t : ℕ) :
    D.format.width + b.target.format.width + b.Flags.width + D.navCost a b.target.d ≤ b.programCost w p t := by
  have he := b.flags_bound
  change D.format.width + b.target.format.width + b.Flags.width + D.navCost a (D.childD a 5) ≤ _
  change b.Flags.width ≤ D.navCost a (D.childD a 5) at he
  unfold programCost Template.Binning.cost linkCost
  omega

private theorem payload_budget (size m V k m' V' p l n : ℕ) :
    (Fmt.payload m V k).width + (Fmt.payload m' V' k).width ≤ W.shipment size m V k m' V' k p l n := by
  refine le_trans ?_ (Nat.le_add_left (W.transferCost m V k m' V' k p) _)
  have h : 2 ≤ 500000 * ((102 + k) ^ 8 + W.W) :=
    (by decide : 2 ≤ 500000).trans (Nat.le_mul_of_pos_right _ (by positivity))
  unfold Contraction.Prices.transferCost
  rw [max_self]
  dsimp only
  calc
    _ ≤ (k + 1) * (2 * V) + (k + 1) * (2 * V') := Nat.add_le_add (Fmt.width_payload ..) (Fmt.width_payload ..)
    _ = 2 * (k + 1) * (V + V') := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h (Nat.le_self_pow (by decide) _))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right ..))

theorem group_budget : P.template.format.width + b.target.format.width + b.Flags.width +
    P.template.navCost a b.target.d + (Fmt.payload P.template.scheme.m P.volume P.height).width +
    (Fmt.payload b.target.m (P.groupedVolume b) P.height).width ≤ P.groupCost b W := by
  rw [add_assoc]
  exact Nat.add_le_add (core_budget b _ _ _) (payload_budget W _ _ _ _ _ _ _ _ _)

end Unification.OmegaNetworks.Compression.Rounds.Layer
end

/-! # Retaining direct adjacency with the regrouped inputs -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Layer
open Assembly Coloring Packing

variable {F : Type} [Field F]

private theorem with_status {I : Type*} {X Y C D E : Format}
    {x : I → X.obj} {y : I → Y.obj} {c : I → C.obj} {d : I → D.obj} {f : X.obj → E.obj}
    {w k u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (h : Computes F u L (X.pair Y) (C.pair D) (fun i => (x i, y i)) (fun i => (c i, d i)) (fun _ => 1) w)
    (g : Circuit F X E f (200 * k))
    (hw : X.width + C.width + E.width + k + Y.width + D.width ≤ w) :
    Computes F u L (X.pair Y) (C.pair (E.pair D)) (fun i => (x i, y i))
      (fun i => (c i, f (x i), d i)) (fun _ => 1) (1000 * w) := by
  have pr : Circuit F (X.pair Y) X Prod.fst ((X.pair Y).width + 2 * X.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  let A := (C.pair D).pair E
  let B := C.pair (E.pair D)
  have post : Circuit F A B (fun i => (i.1.1, i.2, i.1.2)) (A.width + 2 * B.width) := by
    let q : B.pins → A.pins
      | .inl i => .inl (.inl i)
      | .inr (.inl i) => .inr i
      | .inr (.inr i) => .inl (.inr i)
    refine Circuit.project q ?_
    rintro v (i|j|l) <;> rfl
  have status := Computes.of_map (L := L) (x := fun i => (x i, y i)) (y := f ∘ x)
    (Map.circuit hu (pr.comp g)) (fun _ => rfl)
  have h' := (h.pair hu status).comp
    (Computes.of_map (y := fun i => (c i, f (x i), d i)) (Map.circuit hu post) (fun _ => rfl))
  simp only [one_mul] at h'
  refine h'.mono ?_
  simp only [A, B, Format.width_pair]
  omega

variable {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)
    (t : ∀ i, b.Trial (P.presents i) L) (W : Contraction.Prices F)

abbrev maskedCost := 1000 * P.groupCost b W

theorem masked_transfer (q : ℕ) (hd : P.template.scheme.d ≤ 4) (hm : 1 ≤ P.template.scheme.m)
    (size : P.template.scheme.m + 5 * (P.template.scheme.h - a) + P.height + 4 ≤ W.w) :
    Transforms F (b.programArity (P.height + 1)) (b.programKeys (P.height + 1))
      P.snapshot (P.masked b t q) (P.maskedCost b W) := by
  have hu : 3 ≤ b.programArity (P.height + 1) := by unfold Template.Binning.programArity; omega
  let I := P.State × Val x × Val y
  have h := with_status (I := I) (x := fun i => P.data i.1)
    (y := fun i => (P.snapshot.encode i.1 i.2.1 i.2.2).2)
    (c := fun i => b.data (P.data i.1))
    (d := fun i => ((P.grouped b t q).encode i.1 i.2.1 i.2.2).2)
    hu (P.grouped_compute b t W q hd hm size) b.status_net (P.group_budget b W)
  exact Transforms.deterministic (fun i => i) (fun i => ((t i).eval q).symm) h

end Unification.OmegaNetworks.Compression.Rounds.Layer
end

/-! # Uniform arity and size of the complete initial grouping step -/

noncomputable section
namespace Unification.OmegaNetworks.Compression
open Assembly Assembly.Template
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ : ℝ}

theorem Assembly.Template.Binning.key_arity {D : Template F} (b : D.Binning a H T R θ) (w : ℕ)
    {t : Table F} (ht : t ∈ b.programKeys w) : Processor.arity t ≤ b.programArity w := by
  simp only [programKeys, keys, Finset.mem_insert] at ht
  rcases ht with rfl|rfl|rfl|ht
  · simp only [Processor.arity, sendGate, weightTable, lookup, wd_word, programArity, sendArity]; omega
  · simp only [Processor.arity, takeGate, weightTable, lookup, wd_word, programArity, takeArity]; omega
  · simp only [Processor.arity, gate, weightTable, lookup, wd_word, programArity, arity]; omega
  · have h : Processor.arity t ≤ b.tagArity := Group.arity_keys F ht
    unfold programArity arity; omega

namespace Rounds.Layer

abbrev grouping (P : Layer F x y) (b : P.template.Binning a H T R θ) (W : Contraction.Prices F)
    (hd : P.template.scheme.d ≤ 4) (hk : P.template.scheme.k = 0) : Binning.Rate.Case :=
  ⟨F, P.template, a, H, T, R, θ, b, W, P.height, hd, hk⟩

theorem grouped_bound : ∃ k : ℕ, ∀ (F : Type) [Field F] (x y : Wire) (a H T R : ℕ) (θ : ℝ)
    (P : Layer F x y) (b : P.template.Binning a H T R θ) (W : Contraction.Prices F)
    (hd : P.template.scheme.d ≤ 4) (hk : P.template.scheme.k = 0),
    P.volume = 2 ^ P.template.scheme.m + wd x + wd y →
    let i := P.grouping b W hd hk
    b.programArity (P.height + 1) ≤ i.short ^ k ∧
      P.groupCost b W ≤ 2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k + (wd x + wd y) * i.bitBase ^ k := by
  obtain ⟨k, h⟩ := Binning.Rate.total
  refine ⟨k, ?_⟩
  intro F _ x y a H T R θ P b W hd hk hv i
  unfold groupCost groupedVolume
  rw [hv, add_assoc (2 ^ P.template.scheme.m), add_assoc (2 ^ b.target.m)]
  have hj := h i (wd x + wd y)
  simp only [i, grouping] at hj
  exact hj

private theorem enlarge (n k : ℕ) (h : 2 ≤ n) : 1000 * n ^ k ≤ n ^ (k + 10) := by
  rw [pow_add, mul_comm (n ^ k)]
  exact Nat.mul_le_mul_right _ ((by decide : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left h 10))

theorem masked_bound : ∃ k : ℕ, ∀ (F : Type) [Field F] (x y : Wire) (a H T R : ℕ) (θ : ℝ)
    (P : Layer F x y) (b : P.template.Binning a H T R θ) (W : Contraction.Prices F)
    (hd : P.template.scheme.d ≤ 4) (hk : P.template.scheme.k = 0),
    P.volume = 2 ^ P.template.scheme.m + wd x + wd y →
    let i := P.grouping b W hd hk
    b.programArity (P.height + 1) ≤ i.short ^ k ∧
      P.maskedCost b W ≤ 2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k + (wd x + wd y) * i.bitBase ^ k := by
  obtain ⟨k, h⟩ := grouped_bound
  refine ⟨k + 10, ?_⟩
  intro F _ x y a H T R θ P b W hd hk hv i
  obtain ⟨ha, hc⟩ := h F x y a H T R θ P b W hd hk hv
  refine ⟨ha.trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) i.short_two) (Nat.le_add_right ..)), ?_⟩
  calc
    _ ≤ 1000 * (2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k + (wd x + wd y) * i.bitBase ^ k) :=
      Nat.mul_le_mul_left _ hc
    _ = 2 ^ i.m * (1000 * i.long ^ k) + 2 ^ (i.m + i.h) * (1000 * i.short ^ k) + (wd x + wd y) * (1000 * i.bitBase ^ k) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (enlarge _ k i.long_two))
      (Nat.mul_le_mul_left _ (enlarge _ k i.short_two))) (Nat.mul_le_mul_left _ (enlarge _ k i.bitBase_two))

end Rounds.Layer
end Unification.OmegaNetworks.Compression
end
