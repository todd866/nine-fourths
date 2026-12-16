-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardRepost

/-! # Transporting the equality checks of exceptional paths -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Spectral.Packet
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
local notation "L" => terminalWidth Δ Y
local notation "m" => Detour.steps L

theorem old_start (e : U.G.E) :
    U.oldPlace R fit e false = (U.Z.group (U.G.ix e), U.stop R e 0) := by
  unfold stop
  rw [Detour.Switch.path_zero]
  rfl

theorem old_end (e : U.G.E) :
    U.oldPlace R fit e true = (U.Z.group (U.G.ix e), U.stop R e m) := by
  unfold stop
  rw [Detour.Switch.path_last]
  rfl

variable {U V R fit} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {x : U.Value R} {y : V.Value R}
  (al : Alignment R fit fit' σ v z loc x y) {e : U.Z.Exceptional} {f : V.Z.Exceptional}

include al in
theorem Alignment.joins (i : Fin (m + 1))
    (he : (U.Z.group (U.G.ix e.val), U.stop R e.val i.val) = (σ, v, loc))
    (hf : (V.Z.group (V.G.ix f.val), V.stop R f.val i.val) = (σ, z, loc))
    (hn : ∀ b, endName U.post e.val b = endName V.post f.val b) :
    U.joins R x i e ↔ V.joins R y i f := by
  have wire (j : Fin m) (b : Bool) (hj : step j.val b = i.val) :
      x (.inr (.inr (j, e))) = y (.inr (.inr (j, f))) := by
    apply al.wire _ _ b
    · rw [detour_place, hj]; exact he
    · rw [detour_place, hj]; exact hf
    · simp only [rawKey, hn]
  unfold Setup.joins Rule.through
  apply Iff.of_eq
  apply congrArg₂ Eq
  · induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact al.old _ _ false ((U.old_start R fit e.val).trans he) ((V.old_start R fit' f.val).trans hf) (hn false)
    | succ j =>
      simp only [Fin.cons_succ]
      exact wire j true rfl
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact al.old _ _ true ((U.old_end R fit e.val).trans he) ((V.old_end R fit' f.val).trans hf) (hn true)
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact wire j false rfl

variable {Q : Relation U V} {k n : ℕ} (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
include al p hk hr

private theorem pull_detours (hy : V.detours R σ z loc y) : U.detours R σ v loc x := by
  intro i e he
  let t := Detour.Switch.side L i.val
  have hv : Scheme.side U.G e.val t = v := (U.stop_side R e.val i).symm.trans (Prod.mk.inj (Prod.mk.inj he).2).1
  obtain ⟨g, hg, r⟩ := p.unit_pair (k := k) (by omega) e.val t z (Prod.mk.inj he).1 (hv ▸ hr)
  let f : V.Z.Exceptional := ⟨g, mt r.good.mpr e.property⟩
  have hf : (V.Z.group (V.G.ix f.val), V.stop R f.val i.val) = (σ, z, loc) :=
    Prod.ext (r.group' p) (Prod.ext ((V.stop_side R g i).trans hg)
      ((r.stop p (by omega) R i).symm.trans (Prod.mk.inj (Prod.mk.inj he).2).2))
  exact (al.joins i he hf r.name).mpr (hy i f hf)

theorem Alignment.detours : U.detours R σ v loc x ↔ V.detours R σ z loc y :=
  ⟨pull_detours al.symm p.symm hk hr, pull_detours al p hk hr⟩

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Corresponding ports of two programmed rotor copies -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Spectral.Packet
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
  {σ : Cell a} {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}
  {q : Schedule.Address h} {t : R.Hardware}

theorem old_selected (e : U.End v q) (hs : selected R σ loc q t)
    (he : R.root false (U.delivery.inputAt (v, q) e) = t) :
    U.oldPlace R fit e.val.1.val e.val.2 = (σ, v, loc) := by
  rw [old_place, e.property, U.end_root]
  exact Prod.ext ((U.end_group v q e).trans hs.1) (Prod.ext rfl (he ▸ hs.2))

theorem direct_selected (e : U.End v q) (hs : selected R σ loc q t)
    (he : R.root true (U.delivery.outputAt (v, q) e) = t) :
    U.rawPlace R fit (.inl (.inr e.val.1)) e.val.2 = (σ, v, loc) := by
  have aux {x : Site U.G.V h} (p : GoodEnd U.Z.leaf (demands U.G).point U.Z.good x) :
      U.delivery.outputAt x p = (U.delivery.plug p.val.1 p.val.2).2 := by
    obtain ⟨⟨j, b⟩, rfl⟩ := p
    rfl
  rw [direct_place, e.property, U.end_root, ← aux e, he]
  exact Prod.ext ((U.end_group v q e).trans hs.1) (Prod.ext rfl hs.2)

theorem inside_selected (e : U.delivery.LocalWires R (v, q)) (b : Bool) (hs : selected R σ loc q t)
    (he : cond b (U.localSupply R (v, q) e).2 (U.localSupply R (v, q) e).1 = t) :
    U.rawPlace R fit (.inl (.inl ⟨(v, q), e⟩)) b = (σ, v, loc) := by
  rw [local_place]
  unfold localSupply at he
  rw [he]
  exact Prod.ext hs.1 (Prod.ext rfl hs.2)

variable {U V R}

structure Program (v : U.G.V) (z : V.G.V) (q : Schedule.Address h)
    (e : U.End v q ≃ V.End z q) : Prop where
  side : ∀ i, i.val.2 = (e i).val.2
  name : ∀ i, endName U.post i.val.1.val i.val.2 = endName V.post (e i).val.1.val (e i).val.2
  input : ∀ i, U.delivery.inputAt (v, q) i = V.delivery.inputAt (z, q) (e i)
  output : ∀ i, U.delivery.outputAt (v, q) i = V.delivery.outputAt (z, q) (e i)
  layers : U.delivery.layers (v, q) = V.delivery.layers (z, q)
  lane : ∀ i, ((U.delivery.lane (v, q) i).1.cast layers, (U.delivery.lane (v, q) i).2) =
    V.delivery.lane (z, q) (e i)
  config : ∀ j, U.delivery.config (v, q) j = V.delivery.config (z, q) (j.cast layers)

theorem Agree.program (p : Agree U V σ v z) (hq : Site.group a (v, q) = σ) :
    ∃ e, Program (U := U) (V := V) v z q e := by
  obtain ⟨m, e, hm⟩ := p.matching hq
  have name (i : U.End v q) :
      endName U.post i.val.1.val i.val.2 = endName V.post (e i).val.1.val (e i).val.2 := (hm.contact i).symm
  have he (i : U.End v q) : i.val.2 = (e i).val.2 ∧
      Related U V v z i.val.2 i.val.1.val (e i).val.1.val := by
    obtain ⟨j, hj, hr⟩ := p.end_map hq i
    have eq : j = e i := endName_inj V.post V.hu V.Z (z, q) (by
      change endName V.post j.val.1.val j.val.2 = _
      rw [← hj, ← hr.name]
      exact name i)
    subst j
    exact ⟨hj, hr⟩
  refine ⟨e, fun i => (he i).1, name, fun i => p.input hq (he i).2.ix, fun i => (hm.output i).symm, p.layers hq, ?_,
    fun j => p.config hq _ _ rfl⟩
  intro i
  obtain ⟨hl, ht⟩ := Prod.mk.inj (p.lane hq (he i).1 (he i).2)
  exact Prod.ext (Fin.ext hl) ht

theorem Program.wire {e : U.End v q ≃ V.End z q} (p : Program v z q e) (R : Rotor F Y w)
    (i : U.delivery.LocalWires R (v, q)) :
    U.localKey R (v, q) i = V.localKey R (z, q) (R.supplyMap e p.layers i) ∧
    U.localSupply R (v, q) i = V.localSupply R (z, q) (R.supplyMap e p.layers i) := by
  have hl (i : U.End v q) := (Prod.mk.inj (p.lane i)).2
  rcases i with ⟨j, b⟩|⟨j, b⟩|⟨j, b⟩
  · simp only [Rotor.supplyMap, localKey, p.name, localSupply, Rotor.supply, Sum.elim_inl,
      Rotor.pathEdge, p.input, hl, and_self]
  · exact ⟨rfl, rfl⟩
  · simp only [Rotor.supplyMap, localKey, p.name, localSupply, Rotor.supply, Sum.elim_inr,
      Rotor.pathEdge, p.output, hl, and_self]

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Corresponding stations implement the same reset packet -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Finset
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {x : U.Value R} {y : V.Value R}
  (al : Alignment R fit fit' σ v z loc x y)

private theorem pair_read {T : Type} (f : T × Bool → Bool) (i : T) (b : Bool) :
    (if b then f (i, true) else f (i, false)) = f (i, b) := by cases b <;> rfl

variable (U R) (q : Schedule.Address h)

private def rotorIn (v : U.G.V) (x : U.Value R) (i : U.End v q) :=
  if i.val.2 then x (.inl (i.val.1.val, true)) else x (.inl (i.val.1.val, false))

private def rotorOut (v : U.G.V) (x : U.Value R) (i : U.End v q) :=
  x (.inr (.inl (.inr i.val.1)))

private def rotorRead (v : U.G.V) (x : U.Value R) (i : U.delivery.LocalWires R (v, q)) :=
  x (.inr (.inl (.inl ⟨(v, q), i⟩)))

-- Use the same enumeration of incident ends as the abstract delivery.
local instance {V : Type} {h : ℕ} : DecidableEq (Site V h) := Classical.decEq _

local instance {A : Type} [Fintype A] {n : ℕ} : Fintype (R.Supply A n) := inferInstance

private theorem rotor_eval (v : U.G.V) (x : U.Value R) (t : R.Hardware) :
    U.rotorWeight R x ((v, q), t) =
    (R.deployRule (U.delivery.inputAt (v, q)) (U.delivery.outputAt (v, q))
      (U.delivery.config (v, q)) (U.delivery.lane (v, q)) (U.delivery.input (v, q)) (U.delivery.routes (v, q))).entry () t
      (U.rotorIn R q v x) (U.rotorOut R q v x) (U.rotorRead R q v x) := by
  unfold rotorWeight rotorIn rotorOut rotorRead
  rw [Delivery.deploy_entry]

variable {U R q} {t : R.Hardware} {e : U.End v q ≃ V.End z q}
  (prog : Program v z q e) (hs : selected R σ loc q t)

include al prog hs in
private theorem input_eq (i : U.End v q) (hi : R.root false (U.delivery.inputAt (v, q) i) = t) :
    U.rotorIn R q v x i = V.rotorIn R q z y (e i) := by
  unfold rotorIn
  have h := U.old_selected R fit i hs hi
  have h' := V.old_selected R fit' (e i) hs ((congrArg (R.root false) (prog.input i)).symm.trans hi)
  have hn := prog.name i
  rw [← prog.side i] at h' hn
  have eq := al.old _ _ _ h h' hn
  have a := pair_read (x ∘ Sum.inl) i.val.1.val i.val.2
  have b := pair_read (y ∘ Sum.inl) (e i).val.1.val (e i).val.2
  rw [prog.side i] at eq
  rw [prog.side i] at a
  simp only [prog.side i]
  exact a.trans (eq.trans b.symm)

include al prog hs in
private theorem output_eq (i : U.End v q) (hi : R.root true (U.delivery.outputAt (v, q) i) = t) :
    U.rotorOut R q v x i = V.rotorOut R q z y (e i) := by
  have h := U.direct_selected R fit i hs hi
  have h' := V.direct_selected R fit' (e i) hs ((congrArg (R.root true) (prog.output i)).symm.trans hi)
  have hn := prog.name i
  rw [← prog.side i] at h' hn
  exact al.wire _ _ _ h h' (congrArg RawId.direct hn)

include al prog hs in
private theorem inside_eq (i : U.delivery.LocalWires R (v, q))
    (hi : (U.localSupply R (v, q) i).1 = t ∨ (U.localSupply R (v, q) i).2 = t) :
    U.rotorRead R q v x i = V.rotorRead R q z y (R.supplyMap e prog.layers i) := by
  obtain ⟨hkey, heq⟩ := prog.wire R i
  have hs' : ∃ b : Bool, cond b (U.localSupply R (v, q) i).2 (U.localSupply R (v, q) i).1 = t :=
    hi.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  obtain ⟨b, hb⟩ := hs'
  exact al.wire _ _ _ (U.inside_selected R fit i b hs hb)
    (V.inside_selected R fit' (R.supplyMap e prog.layers i) b hs (heq ▸ hb)) hkey

include al in
theorem Alignment.rotor (p : Agree U V σ v z) {q : Schedule.Address h} {t : R.Hardware}
    (hs : selected R σ loc q t) :
    U.rotorWeight R x ((v, q), t) = V.rotorWeight R y ((z, q), t) := by
  obtain ⟨e, prog⟩ := p.program (q := q) hs.1
  rw [rotor_eval, rotor_eval]
  exact R.deploy_map _ _ _ _ _ _ _ _ _ _ _ _ e prog.layers prog.input prog.output
    prog.lane prog.config t _ _ _ _ _ _
    (input_eq al prog hs) (output_eq al prog hs) (inside_eq al prog hs)

include al in
theorem Alignment.main (p : Agree U V σ v z) :
    U.mainValue R σ v loc x = V.mainValue R σ z loc y := by
  unfold mainValue
  refine prod_congr rfl fun q _ => prod_congr rfl fun t _ => ?_
  split
  · exact al.rotor p ‹_›
  · rfl

include al in
theorem Alignment.value {Q : Relation U V} {k n : ℕ} (p : Region U V σ Q n)
    (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z) :
    U.valueAt R fit σ v loc x = V.valueAt R fit' σ z loc y := by
  simp only [value_eq, al.main (p.toSurvey.agree (by omega) hr), al.detours p hk hr]

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Correspondence of both endpoints of each reset supply wire -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c c' : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'}
  (R : Rotor F Y w) (fit : U.Fits R c) (fit' : V.Fits R c')
  (Q : Relation U V) (σ : Cell a) (k : ℕ)

inductive RawMode : U.Raw R → V.Raw R → Prop
  | inside (x : Schedule.Address h) (v z)
      (e : U.delivery.LocalWires R (v, x)) (f : V.delivery.LocalWires R (z, x)) :
      RawMode (.inl (.inl ⟨(v, x), e⟩)) (.inl (.inl ⟨(z, x), f⟩))
  | direct (e : {i // U.Z.good i}) (f : {j // V.Z.good j}) (r : UnitPair Q σ k e.val f.val) :
      RawMode (.inl (.inr e)) (.inl (.inr f))
  | detour (j : Fin (Detour.steps (terminalWidth Δ Y))) (e : U.Z.Exceptional) (f : V.Z.Exceptional)
      (r : UnitPair Q σ k e.val f.val) : RawMode (.inr (j, e)) (.inr (j, f))

structure RawPair (e : U.Raw R) (f : V.Raw R) : Prop where
  mode : RawMode R Q σ k e f
  key : ∀ t, U.rawKey R e t = V.rawKey R f t
  group : ∀ t, (U.rawPlace R fit e t).1 = σ
  group' : ∀ t, (V.rawPlace R fit' f t).1 = σ
  host : ∀ t, Q k (U.rawPlace R fit e t).2.1 (V.rawPlace R fit' f t).2.1
  coord : ∀ t, (U.rawPlace R fit e t).2.2 = (V.rawPlace R fit' f t).2.2

variable {Q σ k} {n : ℕ} (p : Region U V σ Q n)

include p in
theorem RawPair.direct (hk : k + (h - a) + 2 ≤ n)
    (e : {i // U.Z.good i}) (f : {j // V.Z.good j}) (r : UnitPair Q σ k e.val f.val) :
    RawPair R fit fit' Q σ k (.inl (.inr e)) (.inl (.inr f)) := by
  refine ⟨.direct _ _ r, fun t => congrArg RawId.direct (r.name t), ?_, ?_, ?_, ?_⟩
  · intro t; rw [direct_place]; exact r.group
  · intro t; rw [direct_place]; exact r.group' p
  · intro t; rw [direct_place, direct_place]; exact r.hosts t
  · intro t
    rw [direct_place, direct_place]
    exact congrArg Sum.inl (Prod.ext (r.drop p hk t)
      (congrArg (R.root true) (r.plug p hk e.property f.property t)))

include p in
theorem RawPair.detour (hk : k + (h - a) + 2 ≤ n)
    (j : Fin (Detour.steps (terminalWidth Δ Y))) (e : U.Z.Exceptional) (f : V.Z.Exceptional)
    (r : UnitPair Q σ k e.val f.val) :
    RawPair R fit fit' Q σ k (.inr (j, e)) (.inr (j, f)) := by
  refine ⟨.detour _ _ _ r, fun t => congrArg (RawId.detour j.val) (r.name _), ?_, ?_, ?_, ?_⟩
  · intro t; rw [detour_place]; exact r.group
  · intro t; rw [detour_place]; exact r.group' p
  · intro t; simp only [detour_place, stop_side]; exact r.hosts _
  · intro t; rw [detour_place, detour_place]; exact r.stop p hk R _

include p in
/-- A hit at one endpoint identifies a supply at both endpoints.
The peer can use one extra step in the neighborhood relation. -/
theorem Region.raw (hk : k + (h - a) + 3 ≤ n) (e : U.Raw R) (t : Bool) (z : V.G.V)
    (hg : (U.rawPlace R fit e t).1 = σ) (hv : Q k (U.rawPlace R fit e t).2.1 z) :
    ∃ f, (V.rawPlace R fit' f t).2.1 = z ∧ RawPair R fit fit' Q σ (k + 1) e f := by
  rcases e with (⟨⟨v, x⟩, b⟩|j)|⟨i, j⟩
  · simp only [local_place] at hg hv
    obtain ⟨d, hd, hl⟩ := (p.toSurvey.agree (by omega) hv).local_wire hg R b
    refine ⟨.inl (.inl ⟨(z, x), d⟩), by rw [local_place], .inside .., fun _ => hd, ?_, ?_, ?_, ?_⟩
    · intro t; rw [local_place]; exact hg
    · intro t; rw [local_place]; exact hg
    · intro t; rw [local_place, local_place]; exact p.widen (by omega) hv
    · intro t
      simp only [local_place]
      unfold localSupply at hl
      rw [hl]
      rfl
  · simp only [direct_place] at hg hv
    obtain ⟨f, hf, hr⟩ := p.unit_pair (by omega) j.val t z hg hv
    let g := Subtype.mk f (hr.good.mp j.2)
    exact ⟨.inl (.inr g), by rw [direct_place]; exact hf,
      RawPair.direct R fit fit' p (by omega) j g hr⟩
  · simp only [detour_place, stop_side] at hg hv
    obtain ⟨f, hf, hr⟩ := p.unit_pair (by omega) j.val _ z hg hv
    let g : V.Z.Exceptional := ⟨f, mt hr.good.mpr j.2⟩
    exact ⟨.inr (i, g), by simp only [detour_place, stop_side]; exact hf,
      RawPair.detour R fit fit' p (by omega) i j g hr⟩

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Visible and hidden span names at a reset station -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c)

abbrev At := Cell a × (U.result R fit).vertex
abbrev station (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) :=
  (U.place R fit).symm (σ, v, loc)

inductive PortId (R : Rotor F Y w) (h : ℕ) where
  | border (b : Cell h) (j : ℕ)
  | demand (t : Bool) (name : ℕ)
  | line (visible t : Bool) (id : RawId R h)

variable (v : U.At R fit)
local notation "Dlv" => U.result R fit

def portKey : Reset.Port U.post Dlv v → PortId R h
  | .inl ⟨.inl q, _⟩ => .border (U.G.units.place q.val.1).2 q.val.2.val
  | .inl ⟨.inr (e, t), _⟩ => .line true t (U.rawKey R e.val t)
  | .inr ⟨.inl e, _⟩ => .demand false (endName U.post e false)
  | .inr ⟨.inr (.inl e), _⟩ => .demand true (endName U.post e true)
  | .inr ⟨.inr (.inr e), _⟩ => .line false false (U.rawKey R e false)

theorem exterior_key (j : U.post.toPresentation.BorderSpan) (hj) :
    U.portKey R fit v (exterior U.post Dlv v j hj) =
      .border (U.G.units.place j.val.1).2 j.val.2.val := rfl

theorem demand_key (e : U.G.E) (t : Bool) (he) :
    U.portKey R fit v (demand U.post Dlv v e t he) = .demand t (endName U.post e t) := by
  cases t <;> rfl

theorem supply_key (e : U.Raw R) (t : Bool) (he) :
    U.portKey R fit v (supply U.post Dlv v e t he) =
      if ((Dlv).supply e).1 = ((Dlv).supply e).2 then .line false false (U.rawKey R e false)
      else .line true t (U.rawKey R e t) := by
  unfold supply
  split <;> rfl

theorem supply_place (e : U.Raw R) (t : Bool) :
    U.place R fit (supplySite Dlv e t) = U.rawPlace R fit e t := rfl

theorem demand_place (e : U.G.E) (t : Bool) :
    U.place R fit (demandSite Dlv e t) = U.oldPlace R fit e t := by rw [oldPlace, point_eq]

theorem owner_place (p : U.G.V × Cell h) :
    U.place R fit ((Dlv).owner p) = (U.Z.group p.2, p.1,
      .inl (((U.Z.leaf p).drop a).2, R.root false (U.delivery.terminal p))) := rfl

private theorem unique_border {j k : U.post.toPresentation.BorderSpan}
    (he : (Dlv).owner (U.G.units.place j.val.1) = (Dlv).owner (U.G.units.place k.val.1))
    (hb : (U.G.units.place j.val.1).2 = (U.G.units.place k.val.1).2) (hs : j.val.2.val = k.val.2.val) :
    j = k := by
  have hp := congrArg (U.place R fit) he
  rw [owner_place, owner_place] at hp
  have hplace : U.G.units.place j.val.1 = U.G.units.place k.val.1 :=
    Prod.ext (congrArg (fun p => p.2.1) hp) hb
  apply Subtype.ext
  refine Prod.ext ?_ (Fin.ext hs)
  apply U.post.vertex.injective
  rw [U.post.vertex_eq, U.post.vertex_eq, hplace]

private theorem unique_demand {e f : U.G.E} (t : Bool)
    (he : demandSite Dlv e t = demandSite Dlv f t) (hh : endName U.post e t = endName U.post f t) : e = f := by
  apply U.end_inj_at _ hh
  have hp := congrArg (U.place R fit) he
  simp only [demand_place, old_place] at hp
  exact congrArg (fun p => p.2.1) hp

theorem portKey_injective : Function.Injective (U.portKey R fit v) := by
  rintro (⟨j|⟨e, t⟩, he⟩ | ⟨e|e|e, he⟩) (⟨k|⟨f, b⟩, hf⟩ | ⟨f|f|f, hf⟩) hh <;>
    simp [portKey] at hh
  · have : j = k := unique_border U R fit (he.trans hf.symm) hh.1 hh.2
    subst k; rfl
  · obtain ⟨rfl, hk⟩ := hh
    have hp : U.rawPlace R fit e.val t = U.rawPlace R fit f.val t :=
      congrArg (U.place R fit) (he.trans hf.symm)
    have : e = f := Subtype.ext (U.raw_inj R fit (congrArg (fun p => p.2.1) hp) hk)
    subst f; rfl
  · have : e = f := unique_demand U R fit false (congrArg Prod.fst (he.trans hf.symm)) hh
    subst f; rfl
  · have : e = f := unique_demand U R fit true (congrArg Prod.fst (he.trans hf.symm)) hh
    subst f; rfl
  · have hp : U.rawPlace R fit e false = U.rawPlace R fit f false :=
      congrArg (fun p => U.place R fit p.1) (he.trans hf.symm)
    have : e = f := U.raw_inj R fit (congrArg (fun p => p.2.1) hp) hh
    subst f; rfl

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Resident wires and their peer endpoints -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {Q : Relation U V} {k n : ℕ} {t : Bool}

theorem RawPair.loop {e : U.Raw R} {f : V.Raw R} (r : RawPair R fit fit' Q σ k e f)
    (p : Region U V σ Q n) (hk : k ≤ n) :
    ((U.result R fit).supply e).1 = ((U.result R fit).supply e).2 ↔
      ((V.result R fit').supply f).1 = ((V.result R fit').supply f).2 := by
  have eqn : U.rawPlace R fit e false = U.rawPlace R fit e true ↔
      V.rawPlace R fit' f false = V.rawPlace R fit' f true := by
    have ha := p.same (p.widen hk (r.host false)) (p.widen hk (r.host true))
    simp only [Prod.ext_iff, r.group, r.group', r.coord, ha]
  simpa only [rawPlace, Bool.cond_false, Bool.cond_true, Equiv.apply_eq_iff_eq] using eqn

theorem old_at {e : U.G.E} : demandSite (U.result R fit) e t = U.station R fit σ v loc ↔
    U.oldPlace R fit e t = (σ, v, loc) := by
  rw [station, Equiv.eq_symm_apply, demand_place]

theorem raw_at {e : U.Raw R} : supplySite (U.result R fit) e t = U.station R fit σ v loc ↔
    U.rawPlace R fit e t = (σ, v, loc) := (U.place R fit).eq_symm_apply

variable (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
include p hk hr

theorem Region.old_here {e : U.G.E} (he : U.oldPlace R fit e t = (σ, v, loc)) :
    ∃ f, V.oldPlace R fit' f t = (σ, z, loc) ∧ UnitPair Q σ (k + 1) e f := by
  simp only [old_place, Prod.mk.injEq] at he
  obtain ⟨f, hf, r⟩ := p.unit_pair (by omega) e t z he.1 (he.2.1 ▸ hr)
  refine ⟨f, ?_, r⟩
  simp only [old_place, Prod.mk.injEq]
  refine ⟨r.group' p, hf, ?_⟩
  rw [← he.2.2]
  exact congrArg Sum.inl (Prod.ext (r.drop p (by omega) t).symm
    (congrArg (R.root false) (r.terminal p (by omega) t).symm))

theorem Region.raw_here {e : U.Raw R} (he : U.rawPlace R fit e t = (σ, v, loc)) :
    ∃ f, V.rawPlace R fit' f t = (σ, z, loc) ∧ RawPair R fit fit' Q σ (k + 1) e f := by
  obtain ⟨f, hf, r⟩ := p.raw R fit fit' hk e t z (by rw [he]) (by rwa [he])
  exact ⟨f, Prod.ext (r.group' t) (Prod.ext hf ((r.coord t).symm.trans (by rw [he]))), r⟩

theorem Region.raw_pair {e : U.Raw R} {f : V.Raw R}
    (he : U.rawPlace R fit e t = (σ, v, loc)) (hf : V.rawPlace R fit' f t = (σ, z, loc))
    (hn : U.rawKey R e t = V.rawKey R f t) : RawPair R fit fit' Q σ (k + 1) e f := by
  obtain ⟨j, hj, r⟩ := p.raw_here (fit' := fit') hk hr he
  have : j = f := V.raw_inj R fit' (by rw [hj, hf]) ((r.key t).symm.trans hn)
  rwa [this] at r

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # The scheduled reset has a short local factorization -/

noncomputable section
namespace Unification.OmegaNetworks.Packing
open Spectral.Packet Classical

namespace Delivery
variable {P U X W F : Type} [Fintype P] [Field F] [Fintype X] [Fintype U]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ} {Y w : ℕ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u) (R : Rotor F Y w)

theorem deploy_simple : (d.deployRule R).Simple := by
  unfold deployRule
  apply Rule.Simple.join_outputs
  apply Rule.Simple.select
  apply Rule.Simple.place
  apply Rule.Simple.parallel
  intro x
  exact R.deploy_simple _ _ _ _ _ _

end Delivery

namespace Schedule
variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
  {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
  {l : V → Cell h → ℝ} {u g ε : ℝ}
  (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
  (D : Z.Dispatch o w) (R : Rotor F Y w)
  (sw : Detour.Switch (Site V (h - a) × Fin Y) L)
  (ok : ∀ i : U, Z.terminal D (T.point i true) ∈ sw.near (Z.terminal D (T.point i false)))

theorem rule_simple : (Z.rule D R sw ok).Simple := by
  unfold rule
  apply Rule.Simple.partition
  · apply Rule.Simple.congr
    · exact (D.deploy_simple R).place _
    · rfl
  · apply Rule.Simple.place
    unfold Detour.Switch.rule
    apply Rule.Simple.congr
    · exact Rule.path_simple _ _
    · rfl

end Schedule
end Unification.OmegaNetworks.Packing

namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

theorem result_simple (fits : U.Fits R c) : (U.result R fits).rule.Simple :=
  U.Z.rule_simple U.delivery R _ _

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Serializing the outgoing spans and local tensor after a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Allocation

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D}
  {m d h' e ℓ cap : ℕ} {len : B ℓ → ℕ} {decode : B cap → (B e → ℕ → Bool) → F}

local notation "U" => scheme m d h' e ℓ cap len decode
local notation "Host" => endHost (q := q)
local notation "R" => Post.record d e ℓ (Format.addr cap)

variable (A : Allocation p q (scheme m d h' e ℓ cap len decode)) (size : Face p q → B ℓ)
  (payload : Cell a × q.vertex → B cap) (nav : B m → B d → B m)

def header : Face p q → (Post.field d e ℓ).obj
  | .inl j => (size (.inl j), S.direction r (p.vertex j.val.1, j.val.2), false, 0, 0)
  | .inr (b, t) => (size (.inr (b, t)), t, true, A.index (Host b t) (Host b (!t)), A.unitSeat b (!t))

def fields (v : Cell a × q.vertex) : B e → (Post.field d e ℓ).obj :=
  Function.extend (A.seat v) (fun j => A.header size j.val) (fun _ => Post.unused)

def localRecord (v : Cell a × q.vertex) : (R).obj :=
  (true, A.fields size v, payload v)

def records (x : B m) (y : B h') : (R).obj :=
  Function.extend A.vertex (A.localRecord size payload) (fun _ => Post.vacant) (x, y, 0)

def output : (U).format.obj := fun v => (nav v, (R).serial ∘ A.records size payload v)

local notation "out" => A.output size payload nav

theorem read_output (v : (U).Vtx) :
    (U).pattern out v = pattern len decode (A.records size payload v.1 v.2.1) :=
  congrArg (pattern len decode) ((R).serial.symm_apply_apply _)

theorem record_at (v : Cell a × q.vertex) :
    A.records size payload (A.vertex v).1 (A.vertex v).2.1 = A.localRecord size payload v :=
  A.vertex.injective.extend_apply _ _ v

theorem record_vacant (v : (U).Vtx) (hv : v ∉ Set.range A.vertex) :
    A.records size payload v.1 v.2.1 = Post.vacant := by
  have he : (v.1, v.2.1, (0 : B 0)) = v := Prod.ext rfl (Prod.ext rfl (Fin.eq_zero _).symm)
  unfold records
  rw [he]
  exact Function.extend_apply' _ _ _ hv

theorem stored (v : Cell a × q.vertex) :
    Dense.used (Post.order d e ℓ cap ((out (A.host v.2)).2 (A.block v.1))).val ≤
      Dense.used (payload v).val + (Post.headerFmt d e ℓ).width := by
  change Dense.used (Post.order d e ℓ cap
    ((R).serial (A.records size payload (A.vertex v).1 (A.vertex v).2.1))).val ≤ _
  rw [record_at]
  exact Post.order_length (A.localRecord size payload v)

theorem used (j : Face p q) :
    (A.records size payload (A.span j).1.1 (A.span j).1.2.1).2.1 (A.span j).2 = A.header size j := by
  let v := whereAt p q j
  change (A.records size payload (A.vertex v).1 (A.vertex v).2.1).2.1 (A.slot j) = _
  rw [record_at]
  let t : Visible p q v := ⟨j, rfl⟩
  change A.fields size v (A.seat v t) = A.header size t.val
  rw [fields, (A.seat v).injective.extend_apply]

theorem idle (t : (U).Span) (ht : t ∉ Set.range A.span) :
    (A.records size payload t.1.1 t.1.2.1).2.1 t.2 = Post.unused := by
  rcases t with ⟨v, j⟩
  by_cases hv : v ∈ Set.range A.vertex
  · obtain ⟨w, rfl⟩ := hv
    rw [record_at]
    have hn : j ∉ Set.range (A.seat w) := by
      rintro ⟨t, rfl⟩
      exact ht ⟨t.val, Prod.ext (congrArg A.vertex t.property) (A.slot_eq w t)⟩
    change A.fields size w j = _
    rw [fields, Function.extend_apply' _ _ _ hn]
  · rw [record_vacant _ _ _ _ hv]
    rfl

theorem exposed_direction (j : p.toPresentation.BorderSpan) :
    (U).direction out (A.span (.inl j)) = S.direction r (p.vertex j.val.1, j.val.2) := by
  rw [Scheme.direction, read_output]
  simp only [pattern, used, header]

variable (h₀ : len 0 = 0) (hlen : ∀ j, len (size j) = visibleWidth p q j)

include h₀ hlen in
theorem lengths : A.Lengths out where
  used j := by
    rw [Scheme.width, read_output]
    change len ((A.records _ _ _ _).2.1 _).1 = _
    rw [A.used]
    rcases j with j|⟨b, t⟩ <;> exact hlen _
  idle t ht := by
    rw [Scheme.width, read_output]
    change len ((A.records _ _ _ _).2.1 _).1 = _
    rw [A.idle _ _ _ ht]
    exact h₀

local notation "l" => A.lengths size payload nav h₀ hlen

theorem agrees
    (hop : ∀ (b : q.Survivors) t,
      nav (A.host (Host b t)) (A.index (Host b t) (Host b (!t))) = A.host (Host b (!t)))
    (H : ∀ v (x : B e → ℕ → Bool), decode (payload v) x =
      Transcript.sample ((q.contract G.units).table v)
        (fun j => let y := (visibleBits p q v).symm j; x (A.seat v y.1) y.2.val)) :
    A.Agrees l where
  sample v t := by
    rw [table_eq len decode out _ _ (A.read_output size payload nav _), record_at]
    change decode (payload v) _ = _
    rw [H]
    apply congrArg
    funext i
    obtain ⟨⟨j, b⟩, rfl⟩ := (visibleBits p q v).surjective i
    dsimp only [Function.comp_apply]
    rw [Equiv.symm_apply_apply, A.pin_at]
    have ht : b.val < (U).width out (A.vertex v, A.seat v j) := by
      rw [A.length_at l]
      exact b.isLt
    exact dite_eq_left ht
  vacant v hv t := by
    rw [table_eq len decode out _ _ (A.read_output size payload nav _), record_vacant _ _ _ _ hv]
    rfl
  outside j := by
    rw [Scheme.peer, read_output]
    simp only [pattern, used, header, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  idle t ht := by
    rw [Scheme.peer, read_output]
    simp only [pattern, A.idle _ _ t ht, Post.unused, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  dir b t := by
    rw [Scheme.direction, read_output]
    simp only [pattern, used, header]
  link b t := by
    dsimp only
    rw [read_output]
    simp only [pattern, used, header, ↓reduceIte]
  nav b t := hop b t

theorem boundary (H : A.Agrees l) (t : slots x ⊕ slots y) :
    let b := p.toSeating.ends (boundaryEnd _ t)
    let b' := (A.presentation l H).toSeating.ends (boundaryEnd _ t)
    (U).width out b'.1 = S.width r b.1 ∧ (U).direction out b'.1 = S.direction r b.1 ∧
      b'.2.val = b.2.val := by
  obtain ⟨j, rfl⟩ := p.toPresentation.exteriorBits.surjective t
  dsimp only [presentation]
  rw [p.toPresentation.border_pin, A.exposed_pin]
  exact ⟨(l).used (.inl j.1), A.exposed_direction size payload nav j.1, rfl⟩

theorem floor (H : A.Agrees l) {w : ℕ} (hw : ∀ b, w ≤ p.toPresentation.borderWidth b) :
    ∀ b, w ≤ (A.presentation l H).borderWidth b := by
  let p' := A.presentation l H
  intro b
  let j : p'.BorderBit := ⟨b, ⟨0, b.property.1⟩⟩
  obtain ⟨t, ht⟩ := p.toPresentation.exteriorBits.surjective (p'.exteriorBits j)
  have h := (A.boundary size payload nav h₀ hlen H (p'.exteriorBits j)).1
  rw [p'.border_pin, ← ht, p.toPresentation.border_pin] at h
  exact (hw _).trans_eq h.symm

end Unification.OmegaNetworks.Assembly.History.Reset.Allocation
end

/-! # Posting a reset network from descriptions of the local tensors -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Book

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W' : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W' Hcap D}
  {m d h' e cap : ℕ} (b : Book S u e cap)
  (A : Allocation p q (b.scheme m d h')) (nav : B m → B d → B m)

abbrev data (v : Cell a × q.vertex) := b.payload p q v (A.seat v)

abbrev output := A.output (b.size p q) (b.data A) nav

local notation "Host" => Allocation.endHost (q := q)

/-- A recipe witnesses the length bound. Only its decoded function
determines the emitted label. -/
structure Ready : Prop where
  sizes : ∀ j, b.len (b.put (p.toPresentation.borderWidth j)) = p.toPresentation.borderWidth j
  hop : ∀ (t : q.Survivors) i,
    nav (A.host (Host t i)) (A.index (Host t i) (Host t (!i))) = A.host (Host t (!i))
  describe : ∀ v, ∃ c : Recipe S e,
    run b.ord u c = localEval p q v (A.seat v) ∧ Dense.cost c.2 = inherited p q v b.ord
  budget : ∀ v, overhead S e + inherited p q v b.ord ≤ cap

namespace Ready

variable {b A nav} (H : b.Ready A nav)
local notation "out" => b.output A nav
local notation "U" => b.scheme m d h'

include H in
theorem length (j : Face p q) : b.len (b.size p q j) = visibleWidth p q j := by
  cases j with
  | inl j => exact H.sizes j
  | inr _ => exact b.unit

include H in
theorem lengths : A.Lengths out := A.lengths (b.size p q) (b.data A) nav b.zero H.length

include H in
theorem data_spec (v : Cell a × q.vertex) :
    decoder b.ord u cap (b.data A v) = localEval p q v (A.seat v) ∧
      Dense.used (b.data A v).val ≤ overhead S e + inherited p q v b.ord := by
  obtain ⟨c, hc, hl⟩ := H.describe v
  rw [← hl]
  exact canonical_spec c hc (by rw [hl]; exact H.budget v)

theorem agrees : A.Agrees H.lengths :=
  A.agrees (b.size p q) (b.data A) nav b.zero H.length H.hop (fun v t => congrFun (H.data_spec v).1 t)

def posting : (U).Posting out (G.afterReset q) := A.posting H.lengths H.agrees

theorem boundary (t : slots x ⊕ slots y) :
    let i := p.toSeating.ends (boundaryEnd _ t)
    let j := H.posting.toSeating.ends (boundaryEnd _ t)
    (U).width out j.1 = S.width r i.1 ∧ (U).direction out j.1 = S.direction r i.1 ∧
      j.2.val = i.2.val :=
  A.boundary (b.size p q) (b.data A) nav b.zero H.length H.agrees t

theorem floor {w : ℕ} (hw : ∀ j, w ≤ p.toPresentation.borderWidth j) :
    ∀ j, w ≤ H.posting.toPresentation.borderWidth j :=
  A.floor (b.size p q) (b.data A) nav b.zero H.length H.agrees hw

theorem palette (W : Finset ℕ) (hw : ∀ j, p.toPresentation.borderWidth j ∈ W) :
    ∀ j, H.posting.toPresentation.borderWidth j ∈ W := by
  let p' := H.posting.toPresentation
  intro j
  let x : p'.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
  obtain ⟨t, ht⟩ := p.toPresentation.exteriorBits.surjective (p'.exteriorBits x)
  have hh := (H.boundary (p'.exteriorBits x)).1
  rw [p'.border_pin, ← ht, p.toPresentation.border_pin] at hh
  exact Eq.mp (congrArg (· ∈ W) hh.symm) (hw t.1)

include H in
theorem stored (v : Cell a × q.vertex) :
    Dense.used (Post.order d e b.d cap ((out (A.host v.2)).2 (A.block v.1))).val ≤
      (Post.headerFmt d e b.d).width + overhead S e + inherited p q v b.ord := by
  refine (A.stored (b.size p q) (b.data A) nav v).trans ?_
  have := (H.data_spec v).2
  omega

end Ready
end Unification.OmegaNetworks.Assembly.History.Reset.Book
end

/-!
# Expanding relative reset headers

An address bit is either copied from the local suffix or selected
from the parent and its neighbors. Test each possible hop in
parallel. The cost per child is linear in the parent address width.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Child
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

end Unification.OmegaNetworks.Assembly.History.Reset.Child
end

/-!
# Comparing reset headers without block data

The common child graph only needs the graph masks, base depths
and contact totals. Neither the chosen mixer nor the block records
enter this comparison.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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
end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Agreement of both ends of the reserved output links -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # The forms of links in a reset graph -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Translating between hardware links and numbered parts -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Transporting a child link between matching parent neighborhoods -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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
end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Reconstructing child adjacency from the parent computation -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-!
# Numbering child neighbors by relative names

Slot zero is reserved for the child itself. Number its strict
neighbors by the return hop at the parent and the hardware suffix.
The resulting order needs no ambient host names.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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
end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Reassembling a reset from graph headers and block decisions -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Tile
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

end Unification.OmegaNetworks.Assembly.History.Reset.Tile
end

/-! # Applying a selected mixer to the short fields of every host -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Tile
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

end Unification.OmegaNetworks.Assembly.History.Reset.Tile
end

/-! # Old vertices and exterior spans resident at a reset station -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # The visible and hidden carriers at matching reset stations -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Reading the same reset rule on matching port tapes -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Recovering old argument names from a posted local table -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Local equality of contracted reset tables -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # A common numbering of all visible spans at a reset station -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # The peer address of a surviving span after a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Both the header and the exterior return pointer are local -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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
end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Serializing matched local fields and pointers -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # The output template shared by all branches of a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template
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

end Unification.OmegaNetworks.Assembly.Template
end

/-! # Combining local reset histories and the common graph header -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # The static parent of each reset station -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Placing the reset hardware and successively numbering its spans -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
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

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end
