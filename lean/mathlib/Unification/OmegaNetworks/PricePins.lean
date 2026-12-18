-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceWindow
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Image

open Unification.OmegaNetworks.Compression.Rounds

/-!
# One selector per occurrence

Active cells select a local branch by its ordinal. The unused
positions have one valid word, zero, so they do not multiply the
contraction in small characteristic.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Transcript.Selector
open Finset
open scoped Classical
variable {V J : Type} {L : ℕ} [NeZero L] (addr : J ↪ V)
  (S : J → Type) [∀ j, Fintype (S j)] (fits : ∀ j, Fintype.card (S j) ≤ L)

def scatter (x : ∀ j, S j) : V → Fin L :=
  Function.extend addr (fun j => Fin.castLE (fits j) (Fintype.equivFin _ (x j))) (fun _ => 0)

theorem scatter_at (x : ∀ j, S j) (j : J) :
    (scatter addr S fits x (addr j)).val = (Fintype.equivFin (S j) (x j)).val := by
  rw [scatter, addr.injective.extend_apply]
  rfl

theorem scatter_away (x : ∀ j, S j) (v : V) (h : v ∉ Set.range addr) :
    scatter addr S fits x v = 0 := Function.extend_apply' _ _ _ h

def scattered : Selector (∀ j, S j) (V → Fin L) where
  write := scatter addr S fits
  read t := if h : ∃ x, t = scatter addr S fits x then some h.choose else none
  valid t x := by
    split_ifs with h
    · constructor
      · intro he; rw [← Option.some.inj he]; exact h.choose_spec
      · intro he
        congr 1
        funext j
        apply (Fintype.equivFin _).injective
        apply Fin.ext
        rw [← scatter_at addr S fits, ← scatter_at addr S fits, ← h.choose_spec, ← he]
    · exact iff_of_false (by simp) (fun e => h ⟨x, e⟩)

theorem scattered_present (t : V → Fin L) (on : ∀ j, (t (addr j)).val < Fintype.card (S j))
    (off : ∀ v ∉ Set.range addr, t v = 0) : ∃ x, t = scatter addr S fits x := by
  let x j := (Fintype.equivFin (S j)).symm ⟨_, on j⟩
  refine ⟨x, funext fun v => ?_⟩
  by_cases h : v ∈ Set.range addr
  · obtain ⟨j, rfl⟩ := h
    apply Fin.ext
    rw [scatter_at]
    exact (congrArg Fin.val ((Fintype.equivFin (S j)).apply_symm_apply ⟨_, on j⟩)).symm
  · rw [off v h, scatter_away _ _ _ _ _ h]

variable [Fintype V] [Fintype J] {F : Type} [CommMonoidWithZero F]

theorem scattered_weight (t : V → Fin L) (weight : (j : J) → S j → F) (w : V → F)
    (on : ∀ j, w (addr j) = if h : (t (addr j)).val < Fintype.card (S j)
        then weight j ((Fintype.equivFin _).symm ⟨_, h⟩) else 0)
    (off : ∀ v ∉ Set.range addr, w v = if t v = 0 then 1 else 0) :
    (∏ v, w v) = ((scattered addr S fits).read t).elim 0 (fun x => ∏ j, weight j (x j)) := by
  cases h : (scattered addr S fits).read t with
  | none =>
    by_contra! hn
    have live (v : V) : w v ≠ 0 := fun e => hn (prod_eq_zero (mem_univ v) e)
    obtain ⟨x, hx⟩ := scattered_present addr S fits t
      (fun j => by by_contra! hn; exact live (addr j) (by rw [on, dite_eq_right (not_lt.mpr hn)]))
      (fun v hv => by by_contra! hn; exact live v (by rw [off v hv, ite_eq_right hn]))
    rw [((scattered addr S fits).valid t x).mpr hx] at h
    contradiction
  | some x =>
    have he : t = scatter addr S fits x := ((scattered addr S fits).valid _ _).mp h
    let active := univ.image addr
    have hw : (∏ v ∈ active, w v) = ∏ v, w v := prod_subset (subset_univ _) (by
      intro v _ hv
      have hi : v ∉ Set.range addr := by simpa [active] using hv
      rw [off v hi, he, scatter_away _ _ _ _ _ hi, ite_eq_left rfl])
    rw [← hw, show active = univ.image addr from rfl, prod_image addr.injective.injOn]
    apply prod_congr rfl
    intro j _
    simp only [on, he, scatter_at, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

end Unification.OmegaNetworks.Compression.Transcript.Selector
end

/-!
# A local weighted lookup at the initiator

The lookup receives records indexed by a fixed neighborhood walk.
The origin is always entry zero. Repeated addresses are erased before
reconstructing the intrinsic panel.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local
open Coloring
open scoped Classical

variable {F V E T X J L N : Type} [Field F] [Fintype F]
  {r t m d h U R Q M g H D : ℕ} (p l : ℕ) [ExpChar F p]
  (hF : M * (2 * D + 1) < Fintype.card F) (j : Fin (R * M))

local notation "Meta" => Metadata F r t R Q U M N
local notation "Msg" => Reply F r t R (Stamp Q (R * M) U) N

def selected (u : Meta) := u.map Prod.fst = some (finProdFinEquiv.symm j).1

def send (g H : ℕ) (s : B ((d + 1) * U) → Meta) (i : ℕ) : Option Msg :=
  match s 0 with
  | none => none
  | some (v, k, pos, _) =>
    if v = (finProdFinEquiv.symm j).1 then
      (visible s).get p l g H M D hF v (pos (finProdFinEquiv.symm j).2)
        (fun i : Fin (U + 1) => created (fun _ : Unit => k) j () i.val) i
    else none

theorem send_off (s : B ((d + 1) * U) → Meta) (i : ℕ) (e : ¬selected j (s 0)) :
    send p l hF j g H s i = none := by
  unfold send selected at *
  cases e' : s 0 with
  | none => rfl
  | some y =>
    obtain ⟨v, k, pos, w⟩ := y
    simp only [e', Option.map_some, Option.some.injEq] at e
    simp only [ite_eq_right e]

def charge (g H : ℕ) (s : B ((d + 1) * U) → Meta) (i : ℕ) : F :=
  if selected j (s 0) then (send p l hF j g H s i).elim 0 Reply.weight
    else if i = 0 then 1 else 0

namespace Frame
variable [Fintype V] [Fintype E] {a : Atlas V E m d h}
  {π : Palette a (2 * U + 2) R} {ref : Reference J L N V E T X} {pos : V → Fin M → F}
  {origin : Stage F r t T V E X} (c : Palette a (horizon U (R * M) 0) Q)
  (x : Frame (π.plan pos) ref origin (p ^ l) g H Q j.val) (size : V → ℕ)

local notation "C" => commands c p l hF j x
local notation "I" => Fin (Plan.count (π.plan pos) j)
local notation "root" => Plan.root (π.plan pos) j
local notation "A" => π.records c pos x.record (info size x)

omit [Fintype F] [Fintype E] [ExpChar F p] in
theorem selected_iff (v : B m × B h) :
    selected j (A v) ↔ v ∈ Set.range ((root).trans a.coord) := by
  by_cases h : v ∈ Set.range a.coord
  · obtain ⟨w, rfl⟩ := h
    simp only [selected, Palette.records_at, Option.map_some, Option.some.injEq]
    rw [← π.mem_roots]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, congrArg a.coord hi⟩, fun ⟨i, hi⟩ => ⟨i, a.coord.injective hi⟩⟩
  · rw [Palette.records_away _ _ _ _ _ h]
    exact iff_of_false (by simp [selected]) (fun ⟨i, e⟩ => h ⟨_, e⟩)

theorem send_at (i : I) (z : ℕ) :
    send p l hF j g H (A ∘ a.around U (a.coord (root i))) z =
      if h : z < Fintype.card (C i).action.I then
        some ((panel c p l j x i).reply (C i).action ((Fintype.equivFin _).symm ⟨z, h⟩)
          (π.tiles x.record (info size x) (root i))) else none := by
  let v := root i
  have eq : π.mark v = (finProdFinEquiv.symm j).1 := (π.mem_roots _ _).mp ⟨i, rfl⟩
  unfold send
  simp only [Function.comp_apply, Atlas.around_zero, Palette.records_at, Palette.window]
  rw [ite_eq_left eq]
  let y := panel c p l j x i
  have he := (π.tiles x.record (info size x) v).get_spec p l g H M D hF y
    (π.panel_complete _ (x.match'.incident x.layout) _ _ _)
    (π.bodies _ _ _ (x.match'.incident x.layout) _ _) z
  exact he

end Frame
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-! # Charging and broadcasting regional scripts on the fixed host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local.Frame
open Coloring Transcript
open scoped Classical

variable {F V E T X J L N : Type} [Field F] [Fintype F] [Fintype V] [Fintype E]
  {r t m d h U R Q M g H D k : ℕ} {a : Atlas V E m d h}
  {π : Palette a (2 * U + 2) R} {ref : Reference J L N V E T X} {pos : V → Fin M → F}
  {origin : Stage F r t T V E X} (c : Palette a (horizon U (R * M) 0) Q)
  (p l : ℕ) [ExpChar F p] (hF : M * (2 * D + 1) < Fintype.card F) (j : Fin (R * M))
  (x : Frame (π.plan pos) ref origin (p ^ l) g H Q j.val) (size : V → ℕ)

local notation "C" => commands c p l hF j x
local notation "I" => Fin (Plan.count (π.plan pos) j)
local notation "root" => Plan.root (π.plan pos) j
local notation "A" => π.records c pos x.record (info size x)

def budget (F : Type) (P g H M D U : ℕ) : ℕ := breadth P g H M D (Nat.card F + 1) ^ ((U + 1) * (M + 1))

variable (bk : budget F (p ^ l) g H M D U ≤ 2 ^ k)

include bk in
theorem fits (i : I) : Fintype.card (C i).action.I ≤ 2 ^ k :=
  (π.wave_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans bk

def code : Selector (Wave.Index C) (B m × B h → B k) :=
  Selector.scattered ((root).trans a.coord) _ (fits c p l hF j x bk)

local notation "S" => code c p l hF j x bk

def issue (tape : B m × B h → B k) (v : B m × B h) :=
  send p l hF j g H (A ∘ a.around U v) (tape v).val

theorem charge_prod (tape : B m × B h → B k) :
    (∏ v, charge p l hF j g H (A ∘ a.around U v) (tape v).val) =
      ((S).read tape).elim 0 (fun i => ∏ v, (C v).action.weight (i v)) := by
  apply Selector.scattered_weight
  · intro i
    have h := (selected_iff p l j c x size _).mpr (Set.mem_range_self i)
    change selected j (A (a.coord (root i))) at h
    change charge p l hF j g H (A ∘ a.around U (a.coord (root i))) _ = _
    simp only [charge, Function.comp_apply, Atlas.around_zero, h, ↓reduceIte, send_at]
    split_ifs <;> rfl
  · intro v hv
    have h := mt (selected_iff p l j c x size v).mp hv
    simp only [charge, Function.comp_apply, Atlas.around_zero, ite_eq_right h, Fin.val_eq_zero_iff]

theorem issue_at (i : I) (z : Wave.Index C) :
    issue c p l hF j x size ((S).write z) (a.coord (root i)) =
      some (reply c p l hF j x z size i) := by
  have eq := Selector.scatter_at ((root).trans a.coord) _ (fits c p l hF j x bk) z i
  change (((S).write z) (a.coord (root i))).val = _ at eq
  unfold issue
  rw [send_at, eq]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, reply]

omit [Fintype E] in
theorem issue_away (tape : B m × B h → B k) {v : B m × B h} (hv : v ∉ Set.range ((root).trans a.coord)) :
    issue c p l hF j x size tape v = none := by
  apply send_off
  rw [Function.comp_apply, Atlas.around_zero, selected_iff]
  exact hv

end Unification.OmegaNetworks.Compression.Sphere.Surface.Local.Frame
end

/-! # Short selectors in finite extensions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.SphereScale
open Sphere.Surface

/-- The common selector budget includes the field elements used by a
movement step. Their contribution grows logarithmically with the field. -/
def selectorBits (A D M T Q : ℕ) :=
  (A * (1 + Nat.clog 2 (T + 1)) + Nat.clog 2 (Q + 1) * 2) * ((D ^ 5 + 1) * (M + 1))

theorem selector_bound (g ℓ D P b : ℕ) :
    ∃ A : ℕ, ∀ {T d : ℕ}, Scales g ℓ D T P b d → ∀ F : Type,
      let M := room ℓ D g
      let H := energy ℓ D (d * b)
      let N := depth ℓ D g P (d * b)
      let k := selectorBits A D M T (Nat.card F)
      M * (2 * N + 1) < A * (1 + T) ^ A ∧
      initialChoices ℓ D b d ≤ 2 ^ k ∧ Local.Frame.budget F P (2 * g) H M N (D ^ 5) ≤ 2 ^ k ∧
      finalChoices g ℓ D P b d ≤ 2 ^ k := by
  obtain ⟨A, hA⟩ := choice_bound g ℓ D P b
  refine ⟨A, ?_⟩
  intro T d sc F M H N k
  obtain ⟨hr, hv⟩ := hA sc
  let a := initialChoices ℓ D b d
  let x := moveChoices g ℓ D P b d
  let c := finalChoices g ℓ D P b d
  let L := (D ^ 5 + 1) * (M + 1)
  let t := 1 + Nat.clog 2 (T + 1)
  let q := Nat.clog 2 (Nat.card F + 1)
  change a * x * c ≤ 2 ^ (A * t) at hv
  have ha : 0 < a := by unfold a initialChoices; positivity
  have hc : 0 < c := by unfold c finalChoices; positivity
  have hx : 0 < x := by unfold x moveChoices branches breadth window; positivity
  have hb : branches P (2 * g) H M N ≤ x := Nat.le_self_pow (by positivity) _
  have h₀ : A * t ≤ k := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (show 0 < L by unfold L; positivity))
  have hall : a * x * c ≤ 2 ^ k := hv.trans (Nat.pow_le_pow_right (by decide) h₀)
  refine ⟨hr, (Nat.le_mul_of_pos_right a hx).trans ((Nat.le_mul_of_pos_right _ hc).trans hall),
    ?_, (Nat.le_mul_of_pos_left c (Nat.mul_pos ha hx)).trans hall⟩
  have hcore : (M + 1) * window P (2 * g) H N ^ 2 * (N + 1) ≤ 2 ^ (A * t) :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (M * (2 * N) + 1) ^ 2)).trans
      (hb.trans ((Nat.le_mul_of_pos_left x ha).trans ((Nat.le_mul_of_pos_right _ hc).trans hv)))
  change ((M + 1) * window P (2 * g) H N ^ 2 * (N + 1) * (Nat.card F + 1) ^ 2) ^ L ≤ 2 ^ ((A * t + q * 2) * L)
  conv_rhs => rw [pow_mul (2 : ℕ) (A * t + q * 2), pow_add (2 : ℕ) (A * t), pow_mul (2 : ℕ) q]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hcore (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)) _

end Unification.OmegaNetworks.Compression.Rounds.SphereScale
end

/-!
# Routing the reply by a second neighborhood lookup

Repeated addresses at the origin carry identical replies. At an
occupied site, all replies come from the same initiator.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local

open Coloring
open scoped Classical
variable {F V E T X J L N : Type} [Field F] [Fintype F]
  {r t m d h U R Q M g H D b : ℕ} (p l : ℕ) [ExpChar F p]
  (hF : M * (2 * D + 1) < Fintype.card F) (j : Fin (R * M))

local notation "Meta" => Metadata F r t R Q U M N

private def chooseReply {α β : Type} (f : α → Option β) :=
  if h : ∃ i v, f i = some v then some h.choose_spec.choose else none

private theorem choose_some {α β : Type} (f : α → Option β) (v : β)
    (h : ∃ i, f i = some v) (hu : ∀ i w, f i = some w → w = v) :
    chooseReply f = some v := by
  have e : ∃ i v, f i = some v := ⟨h.choose, v, h.choose_spec⟩
  rw [chooseReply, dite_eq_left e, hu _ _ e.choose_spec.choose_spec]

private theorem choose_none {α β : Type} (f : α → Option β) (h : ∀ i, f i = none) :
    chooseReply f = none := by simp [chooseReply, h]

def route (g H : ℕ) (data : B ((d + 1) * (U + 1)) → B ((d + 1) * U) → Meta)
    (index : B ((d + 1) * (U + 1)) → ℕ) : Meta :=
  let msg := chooseReply (fun i => send p l hF j g H (data i) (index i))
  (data 0 0).map fun u => (u.1, u.2.1, u.2.2.1, msg.elim u.2.2.2 (fun m => m.apply u.1 u.2.2.2))

namespace Frame
variable [Fintype V] [Fintype E] {a : Atlas V E m d h}
  {π : Palette a (2 * U + 2) R} {ref : Reference J L N V E T X} {pos : V → Fin M → F}
  {origin : Stage F r t T V E X} (c : Palette a (horizon U (R * M) 0) Q)
  (x : Frame (π.plan pos) ref origin (p ^ l) g H Q j.val) (size : V → ℕ)
  (bk : budget F (p ^ l) g H M D U ≤ 2 ^ b)
  (sel : Wave.Index (commands c p l hF j x))

local notation "C" => commands c p l hF j x
local notation "I" => Fin (Plan.count (π.plan pos) j)
local notation "root" => Plan.root (π.plan pos) j
local notation "A" => π.records c pos x.record (info size x)
local notation "S" => code c p l hF j x bk
local notation "A'" => π.records c pos (Wave.update C x.record sel) (Wave.carryInfo C sel (info size x))

theorem routed (v : B m × B h) :
    route p l hF j g H (fun i => A ∘ a.around U (a.around (U + 1) v i))
      (fun i => ((S).write sel (a.around (U + 1) v i)).val) = A' v := by
  let recv i := issue c p l hF j x size ((S).write sel) (a.around (U + 1) v i)
  unfold route
  simp only [Function.comp_apply, Atlas.around_zero]
  change (A v).map (fun u => (u.1, u.2.1, u.2.2.1,
    (chooseReply recv).elim u.2.2.2 (fun m => m.apply u.1 u.2.2.2))) = _
  by_cases e : v ∈ Set.range a.coord
  swap
  · rw [Palette.records_away _ _ _ _ _ e, Palette.records_away _ _ _ _ _ e]
    rfl
  obtain ⟨w, rfl⟩ := e
  rw [Palette.records_at, Palette.records_at]
  have cand (i u) (hu : recv i = some u) :
      ∃ k : I, a.near (U + 1) (root k) w ∧ u = reply c p l hF j x sel size k := by
    let v := a.around (U + 1) (a.coord w) i
    have hc : v ∈ Set.range ((root).trans a.coord) := by
      by_contra hn
      have h := issue_away c p l hF j x size ((S).write sel) hn
      exact Option.some_ne_none u (hu.symm.trans h)
    obtain ⟨k, hk⟩ := hc
    change a.coord (root k) = v at hk
    refine ⟨k, ((a.around_iff _ _ _).mp ⟨i, hk.symm⟩).symm, ?_⟩
    change issue c p l hF j x size ((S).write sel) v = some u at hu
    rw [← hk, issue_at] at hu
    exact Option.some.inj hu.symm
  by_cases h : ∃ k : I, a.near (U + 1) (root k) w
  · obtain ⟨k, hk⟩ := h
    have hm : chooseReply recv = some (reply c p l hF j x sel size k) := by
      apply choose_some
      · obtain ⟨i, hi⟩ := (a.around_iff _ _ _).mpr hk.symm
        exact ⟨i, by unfold recv; rw [hi, issue_at]⟩
      · intro i u hu
        obtain ⟨k', hk', rfl⟩ := cand i u hu
        rw [sole j hk' hk]
    rw [hm, receive c p l hF j x sel size w k hk]
    rfl
  · push Not at h
    have hm : chooseReply recv = none := choose_none _ (by
      intro i
      cases e : recv i with
      | none => rfl
      | some u =>
        obtain ⟨k, hk, _⟩ := cand i u e
        exact (h k hk).elim)
    rw [hm, untouched c p l hF j x sel size w h]
    rfl

end Frame
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-!
# Common format of an entire wave schedule

The fields of a world may vary with the preceding expansion choices.
Only short metadata records are materialized. Exterior bits pass
through unchanged, in a separate format.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local

open Assembly Coloring
open scoped Classical

/-- Common numerical parameters across the family of input states. -/
structure Design where
  r : ℕ
  t : ℕ
  m : ℕ
  d : ℕ
  h : ℕ
  U : ℕ
  R : ℕ
  Q : ℕ
  M : ℕ
  g : ℕ
  H : ℕ
  D : ℕ
  p : ℕ
  l : ℕ

namespace Design
variable (a : Design)

abbrev row (F N : Type) := Metadata F a.r a.t a.R a.Q a.U a.M N
abbrev waves := a.R * a.M
abbrev chart := a.p ^ a.l
abbrev port (j : ℕ) := Fmt.rows a.m a.d a.h (.addr j)
abbrev Menu (F N A : Type) (j : ℕ) := B j → A × a.row F N

end Design

/-- A scenario supplies the interpretation of the records and a linear
closure, which may sum over the private selectors of all its cells. -/
structure Scenario (F N A : Type) [Field F] (a : Design) (x y : Wire) where
  V : Type
  E : Type
  T : Type
  X : Type
  J : Type
  L : Type
  [fv : Fintype V]
  [fe : Fintype E]
  atlas : Atlas V E a.m a.d a.h
  π : Palette atlas (2 * a.U + 2) a.R
  c : Palette atlas (horizon a.U a.waves 0) a.Q
  ref : Reference J L N V E T X
  origin : Stage F a.r a.t T V E X
  pos : V → Fin a.M → F
  size : V → ℕ
  header : B a.m × B a.h → A
  controls : ∃ keys ext, origin.Controls keys ext
  room : ∀ z, origin.Reach a.chart a.g a.H a.U z → z.Room a.M a.D
  close : Val x → Val y → (X → F) →ₗ[F] F

attribute [instance] Scenario.fv Scenario.fe

namespace Scenario

variable {F N A : Type} [Field F] {a : Design} {x y : Wire} (w : Scenario F N A a x y)
  {j : ℕ}

abbrev At (i : ℕ) := Frame (w.π.plan w.pos) w.ref w.origin a.chart a.g a.H a.Q i

def stored {i : ℕ} (s : w.At i) (v : B a.m × B a.h) : A × a.row F N :=
  (w.header v, w.π.records w.c w.pos s.record (s.info w.size) v)

structure Code (i : ℕ) (menu : a.Menu F N A j) where
  frame : w.At i
  tape : (a.port j).obj
  host : ∀ v, (tape v).1 = w.atlas.graph v
  read : ∀ v, menu ((tape v.1).2 v.2) = w.stored frame v

def eval {i : ℕ} (s : w.At i) (z : Val x) (u : Val y) : F :=
  w.close z u (s.stage.value a.chart)

end Scenario

universe v
variable {F N A : Type} [Field F] {x y : Wire} {a : Design} {I : Type v} {j : ℕ}

def snapshot (w : I → Scenario F N A a x y) (Z : Format) (payload : I → Val x → Val y → Z.obj)
    (i : ℕ) (menu : a.Menu F N A j) : Snapshot.{v} F x y where
  state := Σ s, (w s).Code i menu
  eval s := (w s.1).eval s.2.frame
  port := (a.port j).pair Z
  encode s p q := (s.2.tape, payload s.1 p q)

end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-!
# One selector word per global profile

Each independent shape is written once. Its coordinates sum to the
specified energy. Empty seats have energy zero, which forces zero padding.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical Finset Transcript Coloring

abbrev Digits (M z : ℕ) := Fin M → B z

def tally {M z : ℕ} (p : Digits M z) := ∑ i, (p i).val

namespace Pick
variable {M z : ℕ} {J X : Type} (seat : J ↪ X) (cost : J → ℕ)

def target := Function.extend seat cost (fun _ => 0)

def accepts (p : X → Digits M z) := ∀ x, tally (p x) = target seat cost x

variable (h : ∀ i, cost i < 2 ^ z)

def write (w : Layout.Shapes M cost) : X → Digits M z :=
  Function.extend seat (fun i j => ⟨((w i).val j).val,
    (Nat.le_of_lt_succ ((w i).val j).isLt).trans_lt (h i)⟩) (fun _ _ => 0)

theorem write_at (w : Layout.Shapes M cost) (i : J) (j : Fin M) :
    (write seat cost h w (seat i) j).val = ((w i).val j).val := by
  unfold write
  rw [seat.injective.extend_apply]

theorem accepts_write (w : Layout.Shapes M cost) : accepts seat cost (write seat cost h w) := by
  intro x
  by_cases hx : ∃ j, seat j = x
  · obtain ⟨j, rfl⟩ := hx
    unfold target tally
    rw [seat.injective.extend_apply]
    simp only [write_at]
    exact (w j).property
  · simp [write, target, Function.extend, hx, tally]

def read (p : X → Digits M z) (hp : accepts seat cost p) : Layout.Shapes M cost :=
  fun i =>
    have he : tally (p (seat i)) = cost i := (hp _).trans (seat.injective.extend_apply _ _ i)
    ⟨fun j => ⟨(p (seat i) j).val, Nat.lt_succ_of_le ((single_le_sum
      (fun k _ => Nat.zero_le (p (seat i) k).val) (mem_univ j)).trans_eq he)⟩, he⟩

theorem write_read (p : X → Digits M z) (hp : accepts seat cost p) :
    write seat cost h (read seat cost p hp) = p := by
  funext x j
  by_cases hx : ∃ k, seat k = x
  · obtain ⟨k, rfl⟩ := hx
    exact Fin.ext (write_at _ _ _ _ _ _)
  · have he : tally (p x) = 0 := (hp _).trans (Function.extend_apply' _ _ _ hx)
    have hj : (p x j).val ≤ tally (p x) := single_le_sum (fun i _ => Nat.zero_le (p x i).val) (mem_univ j)
    have hz : p x j = 0 := Fin.ext (by change (p x j).val = 0; omega)
    simp [write, Function.extend, hx, hz]

def selector : Selector (Layout.Shapes M cost) (X → Digits M z) where
  write := write seat cost h
  read p := if hp : accepts seat cost p then some (read seat cost p hp) else none
  valid p w := by
    constructor
    · split_ifs with hp
      · intro e; rw [← Option.some.inj e, write_read]
      · simp
    · rintro rfl
      rw [dite_eq_left (accepts_write _ _ _ _), Option.some.injEq]
      funext i
      apply Subtype.ext
      funext j
      exact Fin.ext (write_at _ _ _ _ _ _)

end Pick
end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-!
# Reading station data without ambient wire names

Operand order determines the raw argument list. The bundle numbering
internal to the diagram need not be observed by a local processor.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Order.Script
open Classical Unification.OmegaNetworks.Compression.Sphere.Layout Transcript Finset

variable {F α : Type} [Field F] {a b : Wire} {G : Bundled F a b}
  (p : Script G α) (v : G.V)

def localValue (x y : List Bool) (f : G.E → Option α) : F :=
  if (∀ e, G.src e = v → f e ≠ none) ∧ (∀ e ∈ p.reads v, f e ≠ none) then
    p.program v x y ((p.reads v).filterMap f) else 0

theorem recipe_eq (x y : View) (f : G.E → Option α)
    (h : ∀ e, G.src e = v ∨ G.dst e = v → (p.call v e).read x y = f e) :
    p.drawing.recipe v x y = p.localValue v x.1 y.1 f := by
  let q := p.call v
  have ag (es : List G.E) (he : ∀ e ∈ es, G.src e = v ∨ G.dst e = v) :
      (∀ c ∈ es.map q, c.read x y ≠ none) ↔ ∀ e ∈ es, f e ≠ none := by
    rw [List.forall_mem_map]
    exact forall₂_congr fun e hi => by rw [h e (he _ hi)]
  have he : ((p.reads v).map q).filterMap (fun c => c.read x y) = (p.reads v).filterMap f := by
    rw [List.filterMap_map]
    exact List.filterMap_congr fun i hi => h i (p.incident _ _ hi)
  change render _ _ _ x y = _
  unfold render localValue
  have hc := ag (checks v) (fun i hi => .inl (mem_filter.mp (mem_toList.mp hi)).2)
  have hr := ag _ (p.incident v)
  unfold q at hc hr he
  simp only [List.forall_mem_append, hc, hr, he]
  simp only [checks, mem_toList, mem_filter, mem_univ, true_and]

def token (w : p.drawing.diagram.End → Bool) (e : G.E) :=
  p.signal e (List.ofFn (fun i => if G.src e = v then w (.inl (.inr ⟨e, i⟩))
    else w (.inr (.inr ⟨e, i⟩))))

theorem weight_eq (w : p.drawing.diagram.End → Bool) :
    p.drawing.diagram.weight v (w ∘ .inl) (w ∘ .inr) =
      p.localValue v ((p.left.ports v).map fun i => w (.inl (.inl i)))
        ((p.right.ports v).map fun i => w (.inr (.inl i))) (p.token v w) := by
  let l₀ := fun i => w (.inl (.inl i))
  let r₀ := fun i => w (.inr (.inl i))
  let l₁ := fun i => w (.inl (.inr i))
  let r₁ := fun i => w (.inr (.inr i))
  let l := p.source.view G.width v l₀ l₁
  let r := p.target.view G.width v r₀ r₁
  have hl : w ∘ Sum.inl = Sum.elim l₀ l₁ := funext fun i => by cases i <;> rfl
  have hr : w ∘ Sum.inr = Sum.elim r₀ r₁ := funext fun i => by cases i <;> rfl
  have he (e : G.E) (he : G.src e = v ∨ G.dst e = v) :
      (p.call v e).read l r = p.token v w e := by
    unfold l r token
    by_cases h : G.src e = v
    · subst v
      simp only [call, ite_true, Call.read, Bool.false_eq_true, ite_false]
      rw [read_side]
    · have ht := he.resolve_left h
      subst v
      simp only [call, ite_eq_right h, Call.read, ite_true]
      rw [read_side]
  rw [hl, hr]
  calc
    _ = p.drawing.recipe v l r := congrArg₂ (p.drawing.recipe v)
      (p.source.read G.width v l₀ l₁) (p.target.read G.width v r₀ r₁)
    _ = p.localValue v l.1 r.1 (p.token v w) := p.recipe_eq v l r _ he
    _ = _ := congrArg₂ (fun a b => p.localValue v a b _) (p.left.values v l₀) (p.right.values v r₀)

end Unification.OmegaNetworks.Compression.Sphere.Order.Script
end

/-! # Printing the star of a labeled network -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical Unification.OmegaNetworks.Compression.Sphere.Layout Coloring

variable {F α A : Type} {a b : Wire} {d : ℕ}

def side (G : Bundled F a b) (s : Bool) : G.E → G.V := cond s G.dst G.src

structure Names (G : Bundled F a b) (A : Type) (d : ℕ) where
  lane : G.E → A
  unique : ∀ s i j, side G s i = side G s j → lane i = lane j → i = j
  near : G.V → G.V → B d

namespace Names
variable {G : Bundled F a b} (N : Names G A d)

def resident (v : G.V) (s : Bool) (k : A) : Option G.E :=
  if h : ∃ i, side G s i = v ∧ N.lane i = k then some h.choose else none

theorem resident_at (s : Bool) (i : G.E) :
    N.resident (side G s i) s (N.lane i) = some i := by
  have h : ∃ j, side G s j = side G s i ∧ N.lane j = N.lane i := ⟨i, rfl, rfl⟩
  rw [resident, dite_eq_left h, N.unique s _ _ h.choose_spec.1 h.choose_spec.2]

theorem resident_spec {v : G.V} {s : Bool} {k : A} {i : G.E}
    (he : N.resident v s k = some i) : side G s i = v ∧ N.lane i = k := by
  unfold resident at he
  split_ifs at he with h
  exact (Option.some.inj he) ▸ h.choose_spec

def target (s : Bool) (i : G.E) := N.near (side G s i) (side G (!s) i)

variable [Field F] (p : Order.Script G α)

def extSize (v : G.V) (s : Bool) := cond s (p.right.ports v).length (p.left.ports v).length

def star (v : G.V) : Star F A d where
  ext := extSize p v
  link s k := (N.resident v s k).map (fun i => (N.target s i, G.width i))
  value x y r := p.localValue v x y (fun e => p.signal e (r (decide (G.src e ≠ v)) (N.lane e)))

theorem link_at (s : Bool) (i : G.E) :
    (N.star p (side G s i)).link s (N.lane i) = some (N.target s i, G.width i) := by
  simp only [star, N.resident_at, Option.map_some]

theorem link_spec {v s k w n} (h : (N.star p v).link s k = some (w, n)) :
    ∃ i, side G s i = v ∧ N.lane i = k ∧ N.target s i = w ∧ G.width i = n := by
  obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, (N.resident_spec hi).1, (N.resident_spec hi).2, Prod.mk.inj he⟩

end Names
end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-! # Uniform-width span metadata of the printed occurrence records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical Unification.OmegaNetworks.Compression.Sphere.Layout Coloring Assembly

structure Engine (F A : Type) where
  m : ℕ
  d : ℕ
  h : ℕ
  e : ℕ
  ℓ : ℕ
  cap : ℕ
  ix : Band A cap ↪ B e
  decode : B ℓ → Assembly.Pattern F d 0 e

variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}

abbrev Engine.scheme (U : Engine F A) : Scheme F :=
  ⟨U.m, U.d, U.h, 0, U.e, U.ℓ, U.decode⟩

/-- A single host slot per occurrence and a shared navigation table. -/
structure Frame (U : Engine F A) (r : U.scheme.format.obj) (N : Names G A U.d)
    (p : Order.Script G α) (u : ℕ) where
  vertex : G.V ↪ U.scheme.Vtx
  pos : 0 < u
  width : ∀ i, u ∣ G.width i
  bound : ∀ i, G.width i / u ≤ U.cap
  active : ∀ v, U.scheme.pattern r (vertex v) = (N.star p v).pattern U.ix u
  inactive : ∀ v ∉ Set.range vertex, U.scheme.pattern r v = Star.vacant
  address : ∀ s i, let v := vertex (side G s i)
    ((r v.1).1 (N.target s i), v.2.1, (0 : B 0)) = vertex (side G (!s) i)

namespace Frame

variable {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

abbrev exterior (v : G.V) (s : Bool) : U.scheme.Span := (H.vertex v, U.ix (s, none))
abbrev unit (s : Bool) (i : G.E) (j : Fin U.cap) : U.scheme.Span :=
  (H.vertex (side G s i), U.ix (s, some (N.lane i, j)))

theorem exterior_info (v : G.V) (s : Bool) :
    U.scheme.width r (H.exterior v s) = Names.extSize p v s ∧
      U.scheme.direction r (H.exterior v s) = s ∧ U.scheme.peer r (H.exterior v s) = none := by
  simp only [Scheme.width, Scheme.direction, Scheme.peer, H.active, Star.pattern, Star.desc_ext,
    Option.map_none, and_true]
  rfl

theorem unit_info (s : Bool) (i : G.E) (j : Fin U.cap) (hj : j.val < G.width i / u) :
    U.scheme.width r (H.unit s i j) = u ∧ U.scheme.direction r (H.unit s i j) = s ∧
      U.scheme.peer r (H.unit s i j) = some (H.unit (!s) i j) := by
  have h := Star.desc_link _ U.ix u (N.link_at p s i) j hj
  simp only [Scheme.width, Scheme.direction, Scheme.peer, H.active, Star.pattern, h,
    true_and, Option.map_some, H.address]

theorem unit_local (s : Bool) (i : G.E) (j : Fin U.cap) (hj : j.val < G.width i / u) :
    (U.scheme.pattern r (H.vertex (side G s i))).peer 0 (H.unit s i j).2 =
      some (N.target s i, 0, (H.unit (!s) i j).2) := by
  rw [H.active]
  exact congrArg (fun a => a.2.2) (Star.desc_link _ U.ix u (N.link_at p s i) j hj)

theorem classify (q : U.scheme.Span)
    (h : 0 < U.scheme.width r q ∨ U.scheme.peer r q ≠ none) :
    (∃ v s, q = H.exterior v s) ∨ ∃ s i j, j.val < G.width i / u ∧ q = H.unit s i j := by
  obtain ⟨v, q⟩ := q
  by_cases hv : v ∈ Set.range H.vertex
  swap
  · simp [Scheme.width, Scheme.peer, H.inactive v hv, Star.vacant] at h
  obtain ⟨v, rfl⟩ := hv
  have hh : 0 < ((N.star p v).desc U.ix u q).1 ∨ ((N.star p v).desc U.ix u q).2.2 ≠ none := by
    simpa only [Scheme.width, Scheme.peer, H.active, Star.pattern, ne_eq, Option.map_eq_none_iff] using h
  rcases Star.active _ _ _ hh with ⟨s, rfl⟩|⟨s, l, j, k, w, rfl, he, hj⟩
  · exact .inl ⟨v, s, rfl⟩
  · obtain ⟨i, rfl, rfl, _, rfl⟩ := N.link_spec p he
    exact .inr ⟨s, i, j, hj, rfl⟩

theorem peer_spec (a b : U.scheme.Span) (h : U.scheme.peer r a = some b) :
    ∃ s i j, j.val < G.width i / u ∧ a = H.unit s i j ∧ b = H.unit (!s) i j := by
  rcases H.classify a (.inr (by rw [h]; simp)) with ⟨v, s, rfl⟩ | ⟨s, i, j, hj, rfl⟩
  · rw [(H.exterior_info v s).2.2] at h; cases h
  · exact ⟨s, i, j, hj, rfl, Option.some.inj (h.symm.trans (H.unit_info s i j hj).2.2)⟩

include H in
theorem proper : U.scheme.Proper r := by
  intro a b h
  obtain ⟨s, i, j, hj, rfl, rfl⟩ := H.peer_spec a b h
  obtain ⟨h₁, h₂, _⟩ := H.unit_info s i j hj
  obtain ⟨h₃, h₄, h₅⟩ := H.unit_info (!s) i j hj
  refine ⟨by simpa using h₅, h₁.trans h₃.symm, ?_⟩
  rw [h₂, h₄]
  cases s <;> decide

end Frame
end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-! # Ordered physical bit offsets in unit spans -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Frame
open Classical Unification.OmegaNetworks.Compression.Sphere.Layout Coloring Assembly

variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}
  {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

abbrev SidePin (p : Order.Script G α) (s : Bool) := (Σ v, Fin (Names.extSize p v s)) ⊕ G.Bit
abbrev SourcePin (p : Order.Script G α) := Σ s : Bool, SidePin p s

private def boolIndex (X : Bool → Type) : (Σ s, X s) ≃ X false ⊕ X true where
  toFun
    | ⟨false, x⟩ => .inl x
    | ⟨true, x⟩ => .inr x
  invFun
    | .inl x => ⟨false, x⟩
    | .inr x => ⟨true, x⟩
  left_inv := by rintro ⟨_|_, _⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

def toEnds (p : Order.Script G α) : SourcePin p ≃ p.drawing.diagram.End :=
  (boolIndex (SidePin p)).trans ((p.left.enum.full.sumCongr (.refl _)).sumCongr
    (p.right.enum.full.sumCongr (.refl _)))

include H in
theorem unit_lt (e : G.E) (j : Fin (G.width e)) : j.val / u < G.width e / u := by
  apply (Nat.div_lt_iff_lt_mul H.pos).mpr
  rw [Nat.div_mul_cancel (H.width e)]
  exact j.isLt

def unitIndex (e : G.E) (j : Fin (G.width e)) : Fin U.cap :=
  ⟨j.val / u, (H.unit_lt e j).trans_le (H.bound e)⟩

def outer (v : G.V) (s : Bool) (j : Fin (Names.extSize p v s)) : U.scheme.Pin r :=
  ⟨H.exterior v s, ⟨j.val, by rw [(H.exterior_info v s).1]; exact j.isLt⟩⟩

def inner (s : Bool) (e : G.E) (j : Fin (G.width e)) : U.scheme.Pin r :=
  ⟨H.unit s e (H.unitIndex e j), ⟨j.val % u, by
    rw [(H.unit_info s e (H.unitIndex e j) (H.unit_lt e j)).1]
    exact Nat.mod_lt _ H.pos⟩⟩

def put : SourcePin p → U.scheme.Pin r
  | ⟨s, .inl ⟨v, j⟩⟩ => H.outer v s j
  | ⟨s, .inr ⟨e, j⟩⟩ => H.inner s e j

theorem put_dir (q : SourcePin p) : U.scheme.direction r (H.put q).1 = q.1 := by
  rcases q with ⟨s, ⟨v, j⟩ | ⟨e, j⟩⟩
  · exact (H.exterior_info v s).2.1
  · exact (H.unit_info s e _ (H.unit_lt e j)).2.1

private theorem injective : Function.Injective H.put := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  have ht : s = t := (H.put_dir ⟨s, i⟩).symm.trans (h ▸ H.put_dir ⟨t, j⟩)
  subst t
  have hv := congrArg (fun p => p.1.1) h
  have hk := congrArg (fun p => p.1.2) h
  have ho := congrArg (fun p => p.2.val) h
  rcases i with ⟨v, i⟩|⟨e, i⟩ <;> rcases j with ⟨w, j⟩|⟨f, j⟩
  · have he : v = w := H.vertex.injective hv
    subst w
    have hi : i = j := Fin.ext ho
    rw [hi]
  · cases U.ix.injective hk
  · cases U.ix.injective hk
  · have hkey := Prod.mk.inj (Option.some.inj (Prod.mk.inj (U.ix.injective hk)).2)
    have he : e = f := N.unique s _ _ (H.vertex.injective hv) hkey.1
    subst f
    have hdiv : i.val / u = j.val / u := congrArg Fin.val hkey.2
    change i.val % u = j.val % u at ho
    have hij : i = j := Fin.ext (by
      rw [← Nat.mod_add_div i.val u, ho, hdiv, Nat.mod_add_div])
    rw [hij]

omit [Field F] in
private theorem pin_ext {x y : U.scheme.Pin r} (h : x.1 = y.1) (hv : x.2.val = y.2.val) : x = y :=
  Sigma.ext h ((Fin.heq_ext_iff (congrArg (U.scheme.width r) h)).mpr hv)

private theorem surjective : Function.Surjective H.put := by
  rintro ⟨q, j⟩
  rcases H.classify q (.inl (Nat.zero_lt_of_lt j.isLt)) with ⟨v, s, rfl⟩|⟨s, e, i, hi, rfl⟩
  · let k : Fin (Names.extSize p v s) := ⟨j.val, lt_of_lt_of_eq j.isLt (H.exterior_info v s).1⟩
    exact ⟨⟨s, .inl ⟨v, k⟩⟩, pin_ext rfl rfl⟩
  · have hj : j.val < u := lt_of_lt_of_eq j.isLt (H.unit_info s e i hi).1
    let k : Fin (G.width e) := ⟨u * i.val + j.val, by
      have h := Nat.mul_le_mul_right u hi
      rw [Nat.div_mul_cancel (H.width e), Nat.succ_mul, mul_comm i.val] at h
      omega⟩
    have hk : H.unitIndex e k = i := Fin.ext (by
      change (u * i.val + j.val) / u = i.val
      rw [Nat.mul_add_div H.pos, Nat.div_eq_of_lt hj, add_zero])
    refine ⟨⟨s, .inr ⟨e, k⟩⟩, pin_ext (congrArg (H.unit s e) hk) ?_⟩
    change (u * i.val + j.val) % u = j.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

def ends : p.drawing.diagram.End ≃ U.scheme.Pin r :=
  (toEnds p).symm.trans (Equiv.ofBijective _ ⟨H.injective, H.surjective⟩)

theorem at_end (q : SourcePin p) : H.ends (toEnds p q) = H.put q := by
  rw [ends, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem directed_end (q : p.drawing.diagram.End) : U.scheme.direction r (H.ends q).1 = q.isRight := by
  obtain ⟨⟨s, v⟩, rfl⟩ := (toEnds p).surjective q
  rw [H.at_end, H.put_dir]
  cases s <;> rfl

theorem owner (q : p.drawing.diagram.End) : (H.ends q).1.1 = H.vertex (p.drawing.diagram.station q) := by
  obtain ⟨⟨s, q⟩, rfl⟩ := (toEnds p).surjective q
  rw [H.at_end]
  rcases q with ⟨v, j⟩|⟨e, j⟩
  · cases s
    · exact congrArg H.vertex ((p.source.owner G.width (.inl (p.left.enum.get v j))).trans
        (p.left.enum.owner v j)).symm
    · exact congrArg H.vertex ((p.target.owner G.width (.inl (p.right.enum.get v j))).trans
        (p.right.enum.owner v j)).symm
  · cases s
    · exact congrArg H.vertex (p.drawing.source ⟨e, j⟩).symm
    · exact congrArg H.vertex (p.drawing.target ⟨e, j⟩).symm

end Unification.OmegaNetworks.Compression.Sphere.Print.Frame
end

/-!
# Intrinsic operand programs

Ordinary operations observe a list in order. Equality tests observe
only the set of compared pairs, even on invalid codes.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical Unification.OmegaNetworks.Compression.Sphere.Layout
open Unification.OmegaNetworks.Compression.Sphere.Order

abbrev Policy (F α A : Type) := List Bool → List Bool → (A → Option α) → F
variable {F α A B : Type} [Field F]

def operation (p : Program F α) (xs : List A) : Policy F α A :=
  fun x y f => if ∀ i ∈ xs, f i ≠ none then p x y (xs.filterMap f) else 0

def tests (s : Set (A × A)) : Policy F α A :=
  fun _ _ f => if ∀ i ∈ s, f i.1 ≠ none ∧ f i.1 = f i.2 then 1 else 0

theorem operation_reindex (p : Program F α) (xs : List A) (g : A → B) (f : B → Option α)
    (x y : List Bool) :
    operation p (xs.map g) x y f = operation p xs x y (f ∘ g) := by
  simp only [operation, List.forall_mem_map, List.filterMap_map, Function.comp_apply]

theorem operation_congr (p : Program F α) (xs : List A) (x y : List Bool)
    (f g : A → Option α) (h : ∀ i ∈ xs, f i = g i) :
    operation p xs x y f = operation p xs x y g := by
  have ht : (∀ i ∈ xs, f i ≠ none) ↔ ∀ i ∈ xs, g i ≠ none :=
    forall₂_congr fun i hi => by rw [h i hi]
  simp only [operation, ht, List.filterMap_congr h]

private theorem test_cons (a b : α) (l : List α) (x y : List Bool) :
    checkPairs x y (a :: b :: l) = if a = b then checkPairs (F := F) x y l else 0 := by
  by_cases h : a = b <;> simp [checkPairs, equalPairs, h]

private theorem op_cons (a b : A) (l : List A) (x y : List Bool) (f : A → Option α) :
    operation checkPairs (a :: b :: l) x y f =
      if f a ≠ none ∧ f a = f b then operation (F := F) checkPairs l x y f else 0 := by
  unfold operation
  simp only [List.forall_mem_cons, List.filterMap_cons]
  cases f a <;> cases f b <;> simp [test_cons]
  split_ifs <;> simp_all

theorem operation_pairs (l : List (A × A)) :
    operation (F := F) (α := α) checkPairs (pairs l) = tests {i | i ∈ l} := by
  funext x y f
  induction l with
  | nil => simp [pairs, operation, tests, checkPairs, equalPairs]
  | cons p l ih =>
    change operation checkPairs (p.1 :: p.2 :: pairs l) x y f = _
    rw [op_cons, ih]
    simp only [tests, Set.mem_ofPred_eq, List.forall_mem_cons, ite_and]
    congr!

theorem reindex_pairs (l : List (A × A)) (id : A → B) :
    operation (F := F) (α := α) checkPairs ((pairs l).map id) =
      tests {i | ∃ j ∈ l, Prod.map id id j = i} := by
  have h : (pairs l).map id = pairs (l.map (Prod.map id id)) := by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (fun xs => id a.1 :: id a.2 :: xs) ih
  rw [h, operation_pairs]
  simp only [List.mem_map]

def policy {a b : Wire} {G : Bundled F a b} (p : Script G α) (lane : G.E → A) (v : G.V) :=
  operation (p.program v) ((p.reads v).map lane)

end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-!
# Locality of a printed star

The set of incident channels, their local endpoint names and the local
operand program determine the output. Absolute vertex and channel IDs
are absent from the arguments of `printStar`.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical Unification.OmegaNetworks.Compression.Sphere.Layout Coloring
open Unification.OmegaNetworks.Compression.Sphere.Order

structure Arc (α A X : Type) where
  key : A
  side : Bool → X
  width : ℕ
  decoder : Decoder α

variable {F α A X : Type} [Field F] {a b : Wire} {G : Bundled F a b} {d : ℕ}

def touches (G : Bundled F a b) (v : G.V) (e : G.E) : Prop := G.src e = v ∨ G.dst e = v

omit [Field F] in
theorem touches_side (G : Bundled F a b) (s : Bool) (e : G.E) : touches G (side G s e) e := by
  cases s <;> simp [touches, side]

def Unique (G : Bundled F a b) (lane : G.E → A) :=
  ∀ v e f, touches G v e → touches G v f → lane e = lane f → e = f

def Unique.names (lane : G.E → A) (h : Unique G lane) (near : G.V → G.V → B d) : Names G A d :=
  ⟨lane, fun s i j he => h _ i j (touches_side _ s i) (he ▸ touches_side _ s j), near⟩

def arc (p : Script G α) (lane : G.E → A) (name : G.V → X) (e : G.E) : Arc α A X :=
  ⟨lane e, fun s => name (side G s e), G.width e, p.signal e⟩

def cloud (p : Script G α) (lane : G.E → A) (name : G.V → X) (v : G.V) :=
  arc p lane name '' {e | touches G v e}

def lookup (s : Set (Arc α A X)) (k : A) :=
  if h : ∃ c ∈ s, c.key = k then some h.choose else none

theorem lookup_at {s : Set (Arc α A X)} (h : Set.InjOn Arc.key s) {c : Arc α A X} (hc : c ∈ s) :
    lookup s c.key = some c := by
  have he : ∃ a ∈ s, a.key = c.key := ⟨c, hc, rfl⟩
  rw [lookup, dite_eq_left he, h he.choose_spec.1 hc he.choose_spec.2]

theorem lookup_mem {s : Set (Arc α A X)} {c : Arc α A X} {k} (h : lookup s k = some c) :
    c ∈ s ∧ c.key = k := by
  unfold lookup at h
  split_ifs at h with he
  exact Option.some.inj h ▸ he.choose_spec

def printStar (v : X) (s : Set (Arc α A X)) (near : X → X → B d)
    (ext : Bool → ℕ) (policy : Policy F α A) : Star F A d where
  ext := ext
  link b k := (lookup s k).bind fun c =>
    if c.side b = v then some (near v (c.side (!b)), c.width) else none
  value x y r :=
    let f k := (lookup s k).bind fun c => c.decoder (r (decide (c.side false ≠ v)) k)
    if ∀ c ∈ s, c.side false = v → f c.key ≠ none then policy x y f else 0

theorem star_eq (N : Names G A d) (p : Script G α) (v : G.V) (name : G.V → X)
    (hu : Unique G N.lane)
    (hd : ∀ e, touches G v e → ∀ b, name (side G b e) = name v → side G b e = v)
    (near : X → X → B d)
    (hn : ∀ b e, side G b e = v → near (name v) (name (side G (!b) e)) = N.target b e) :
    N.star p v = printStar (name v) (cloud p N.lane name v) near
      (Names.extSize p v) (policy p N.lane v) := by
  let s := cloud p N.lane name v
  let t := arc p N.lane name
  have inj : Set.InjOn Arc.key s := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ h
    rw [hu v e f he hf h]
  have atKey (e) (he : touches G v e) : lookup s (N.lane e) = some (t e) :=
    lookup_at inj ⟨e, he, rfl⟩
  have side_eq (e) (he : touches G v e) (b) : (t e).side b = name v ↔ side G b e = v :=
    ⟨hd e he b, congrArg name⟩
  unfold Names.star printStar
  congr 1
  · funext b k
    change (N.resident v b k).map _ = (lookup s k).bind _
    cases he : N.resident v b k with
    | some e =>
      obtain ⟨hq, rfl⟩ := N.resident_spec he
      have hv : touches G v e := hq ▸ touches_side G b e
      rw [atKey _ hv, Option.bind_some, ite_eq_left ((side_eq _ hv b).mpr hq)]
      simp only [Option.map_some, t, arc, hn b e hq]
    | none =>
      cases hk : lookup s k with
      | none => rfl
      | some q =>
        obtain ⟨⟨e, hv, rfl⟩, rfl⟩ := lookup_mem hk
        have hx : (t e).side b ≠ name v := by
          intro h
          have hv' := (side_eq _ hv _).mp h
          have := N.resident_at b e
          change N.resident v b (N.lane e) = none at he
          rw [hv', he] at this
          contradiction
        exact (ite_eq_right hx).symm
  · funext x y r
    let f k := (lookup s k).bind fun c => c.decoder (r (decide (c.side false ≠ name v)) k)
    let g e := p.signal e (r (decide (G.src e ≠ v)) (N.lane e))
    have hf (e) (he : touches G v e) : f (N.lane e) = g e := by
      unfold f
      rw [atKey _ he, Option.bind_some]
      simp only [ne_eq, side_eq e he]
      rfl
    have hc : (∀ c ∈ s, c.side false = name v → f c.key ≠ none) ↔
        ∀ e, G.src e = v → g e ≠ none := by
      constructor
      · intro h e he
        rw [← hf e (.inl he)]
        exact h (t e) ⟨e, .inl he, rfl⟩ (congrArg name he)
      · rintro h _ ⟨e, he, rfl⟩ ht
        exact (hf e he).symm ▸ h e (hd e he _ ht)
    change p.localValue v x y g =
      if ∀ c ∈ s, c.side false = name v → f c.key ≠ none then policy p N.lane v x y f else 0
    have hv := operation_congr (p.program v) (p.reads v) x y (f ∘ N.lane) g
      (fun i hi => hf i (p.incident _ _ hi))
    simp only [hc, policy, operation_reindex, hv]
    simp only [Script.localValue, operation, ite_and]
    congr!

end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-!
# Local paths in a typed channel inventory

A path follows the two host branches of the old channel. Its short
name contains the old name and a hop index. Only the incident part of
the old host's branch map is needed.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical Unification.OmegaNetworks.Compression.Sphere.Layout

variable {F X Y A α I V : Type} {a b : Wire} {d : ℕ} {G : Bundled F a b} {T : Trie V d}

abbrev legs (d : ℕ) := (d + 1) + (d + 1)
abbrev Layer (A : Type) (d : ℕ) := A × Fin (legs d + 1)
abbrev Branch (X : Type) (d : ℕ) := X → X → Fin (d + 1) → Address d

def root : Node X d → X := Sum.elim id Prod.fst

def lift (f : X → Y) : Node X d → Node Y d := Sum.map f (Prod.map f id)

theorem lift_eq {f : X → Y} {u v : Node X d} (h : f (root u) = f (root v) → root u = root v)
    (he : lift f u = lift f v) : u = v := by
  rcases u with u|⟨u, i⟩ <;> rcases v with v|⟨v, j⟩
  · exact congrArg Sum.inl (h (Sum.inl.inj he))
  · cases he
  · cases he
  · obtain ⟨hu, hi⟩ := Prod.mk.inj (Sum.inr.inj he)
    exact congrArg Sum.inr (Prod.ext (h hu) hi)

namespace Arc
variable (c : Arc α A X) (w : Branch X d)

def branch (s : Bool) (j : Fin (d + 1)) : Relay X d :=
  (c.side s, j, w (c.side s) (c.side (!s)) j)

def via := Fin.append (c.branch w false) (fun j => c.branch w true j.rev)

def endAt (i : Fin (legs d + 1)) : Bool → Node X d
  | false => Fin.cases (.inl (c.side false)) (fun j => .inr (c.via w j)) i
  | true => Fin.lastCases (.inl (c.side true)) (fun j => .inr (c.via w j)) i

def hop (u : ℕ) (i : Fin (legs d + 1)) : Arc α (Layer A d) (Node X d) :=
  ⟨(c.key, i), c.endAt w i, Diagram.padWidth u c.width, Order.Decoder.pad u c.width c.decoder⟩

end Arc

variable (H : Fanout G T I) (u : ℕ) (lane : G.E → A)

def layer (i : (H.pad u).route.Hop) : Layer A d := (lane i.1, i.2)

theorem via_root (e : G.E) (i : Fin (legs d)) :
    touches G ((H.pad u).route.via e i).1 e := by
  induction i using Fin.addCases
  · simp only [Fin.append_left]; exact .inl rfl
  · simp only [Fin.append_right]; exact .inr rfl

variable [Field F]

theorem end_root (s : Bool) (i : (H.pad u).route.Hop) :
    touches G (root (side (H.pad u).route.net s i)) i.1 := by
  obtain ⟨e, j⟩ := i
  cases s
  · induction j using Fin.cases with
    | zero => exact .inl rfl
    | succ j => exact via_root H u e j
  · change touches G (root ((H.pad u).route.dst ⟨e, j⟩)) e
    induction j using Fin.lastCases with
    | last => simp only [Routes.dst, Fin.lastCases_last]; exact .inr rfl
    | cast j => simp only [Routes.dst, Fin.lastCases_castSucc]; exact via_root H u e j

theorem contact_root {v : Node G.V d} {i : (H.pad u).route.Hop}
    (h : touches (H.pad u).route.net v i) : touches G (root v) i.1 := by
  rcases h with rfl | rfl
  · exact end_root H u false i
  · exact end_root H u true i

theorem unique_layer (hu : Unique G lane) : Unique (H.pad u).route.net (layer H u lane) := by
  rintro v ⟨e, i⟩ ⟨f, j⟩ he hf eq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
  have heq : e = f := hu _ _ _ (contact_root H u he) (contact_root H u hf) h₁
  subst f
  exact congrArg (Sigma.mk e) h₂

variable (p : Order.Script G α) (name : G.V → X) (w : Branch X d)

def Follows (e : G.E) : Prop :=
  ∀ s, w (name (side G s e)) (name (side G (!s) e)) =
    T.address (H.site (side G s e)).1 (H.site (side G (!s) e)).1

omit [Field F] in
theorem map_via (e : G.E) (h : Follows H name w e) (i : Fin (legs d)) :
    Prod.map name id ((H.pad u).route.via e i) = (arc p lane name e).via w i := by
  unfold Follows at h
  induction i using Fin.addCases
  all_goals simp only [Arc.via, Fin.append_left, Fin.append_right, Arc.branch, arc, h]
  all_goals rfl

theorem map_end (e : G.E) (h : Follows H name w e) (i : Fin (legs d + 1)) (s : Bool) :
    lift name (side (H.pad u).route.net s ⟨e, i⟩) = (arc p lane name e).endAt w i s := by
  cases s
  · induction i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg Sum.inr (map_via H u lane p name w e h j)
  · change lift name ((H.pad u).route.dst ⟨e, i⟩) = _
    induction i using Fin.lastCases with
    | last => simp only [Routes.dst, Fin.lastCases_last, Arc.endAt]; rfl
    | cast j =>
      simp only [Routes.dst, Fin.lastCases_castSucc, Arc.endAt]
      exact congrArg Sum.inr (map_via H u lane p name w e h j)

theorem map_arc (e : G.E) (h : Follows H name w e) (i : Fin (legs d + 1)) :
    arc ((p.pad u).route (H.pad u).route) (layer H u lane) (lift name) ⟨e, i⟩ =
      (arc p lane name e).hop w u i := by
  apply congrArg₂ (fun side dec => Arc.mk (lane e, i) side (Diagram.padWidth u (G.width e)) dec)
  · exact funext (map_end H u lane p name w e h i)
  · exact p.signal_pad u e

end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-! # The incident routed channels are determined by the original star -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical Unification.OmegaNetworks.Compression.Sphere.Layout

variable {F X A α I V : Type} [Field F] {a b : Wire} {d : ℕ} {G : Bundled F a b}
  {T : Trie V d}

def Same (name : G.V → X) (v : G.V) :=
  ∀ e, touches G v e → ∀ s, name (side G s e) = name v → side G s e = v

omit [Field F] in
theorem Same.ends {name : G.V → X} {v q : G.V} (h : Same name v)
    (e : G.E) (hv : touches G v e) (hq : touches G q e) (he : name q = name v) : q = v := by
  rcases hq with rfl | rfl
  · exact h e hv false he
  · exact h e hv true he

def channels (z : Node X d) (w : Branch X d) (u : ℕ) (s : Set (Arc α A X)) :=
  {c | ∃ a ∈ s, ∃ i, a.hop w u i = c ∧ (c.side false = z ∨ c.side true = z)}

variable (H : Fanout G T I) (u : ℕ) (lane : G.E → A)
  (p : Order.Script G α) (name : G.V → X) (w : Branch X d)

theorem reflect_end (v : Node G.V d) (hs : Same name (root v))
    (e : G.E) (he : touches G (root v) e) (i : Fin (legs d + 1)) (b : Bool)
    (hh : lift name (side (H.pad u).route.net b ⟨e, i⟩) = lift name v) :
    side (H.pad u).route.net b ⟨e, i⟩ = v :=
  lift_eq (hs.ends e he (end_root H u b ⟨e, i⟩)) hh

theorem same_layer (v : Node G.V d) (hs : Same name (root v)) :
    Same (G := (H.pad u).route.net) (lift name) v := by
  rintro ⟨e, i⟩ he b hh
  exact reflect_end H u name v hs e (contact_root H u he) i b hh

theorem routed_cloud (v : Node G.V d) (hs : Same name (root v))
    (hf : ∀ e, touches G (root v) e → Follows H name w e) :
    cloud ((p.pad u).route (H.pad u).route) (layer H u lane) (lift name) v =
      channels (lift name v) w u (cloud p lane name (root v)) := by
  ext c
  constructor
  · rintro ⟨⟨e, i⟩, he, rfl⟩
    have h := contact_root H u he
    refine ⟨_, ⟨e, h, rfl⟩, i, (map_arc H u lane p name w e (hf e h) i).symm, ?_⟩
    exact he.imp (congrArg (lift name)) (congrArg (lift name))
  · rintro ⟨_, ⟨e, he, rfl⟩, i, rfl, h⟩
    have heq := map_arc H u lane p name w e (hf e he) i
    refine ⟨⟨e, i⟩, ?_, heq⟩
    rw [← heq] at h
    exact h.imp (reflect_end H u name v hs e he i false) (reflect_end H u name v hs e he i true)

end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-! # Reading the original operands or comparing the two hops at a relay -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical Unification.OmegaNetworks.Compression.Sphere.Layout
open Unification.OmegaNetworks.Compression.Sphere.Order

variable {F X A α I V : Type} [Field F] {a b : Wire} {d : ℕ} {G : Bundled F a b}
  {T : Trie V d}

def endpoint (x : X) (s : Set (Arc α A X)) (i : A) : Layer A d :=
  (i, if ∃ c ∈ s, c.key = i ∧ c.side false = x then 0 else Fin.last _)

def through (x : Relay X d) (w : Branch X d) (s : Set (Arc α A X)) :
    Set (Layer A d × Layer A d) :=
  {p | ∃ c ∈ s, ∃ i, c.via w i = x ∧ ((c.key, i.castSucc), (c.key, i.succ)) = p}

def routePolicy (x : Node X d) (w : Branch X d) (s : Set (Arc α A X))
    (p : Policy F α A) : Policy F α (Layer A d) :=
  match x with
  | .inl v => fun l r f => p l r (f ∘ endpoint v s)
  | .inr v => tests (through v w s)

variable (H : Fanout G T I) (u : ℕ) (lane : G.E → A)
  (p : Order.Script G α) (name : G.V → X) (w : Branch X d)

omit [Field F] in
private theorem endpoint_eq (hu : Unique G lane) (v : G.V) (hs : Same name v)
    (e : G.E) (he : touches G v e) :
    layer H u lane (Script.endpoint (H.pad u).route v e) =
      endpoint (name v) (cloud p lane name v) (lane e) := by
  have eq : (∃ c ∈ cloud p lane name v, c.key = lane e ∧ c.side false = name v) ↔ G.src e = v := by
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hk, hp⟩
      rw [hu _ _ _ hi he hk] at hp
      exact hs e he false hp
    · intro h
      exact ⟨_, ⟨e, he, rfl⟩, rfl, congrArg name h⟩
  unfold endpoint Script.endpoint
  simp only [eq]
  split_ifs <;> rfl

omit [Field F] in
private theorem through_eq (v : Relay G.V d) (hs : Same name v.1)
    (hf : ∀ e, touches G v.1 e → Follows H name w e) :
    {i | ∃ j ∈ Script.matched (H.pad u).route v, Prod.map (layer H u lane) (layer H u lane) j = i} =
      through (Prod.map name id v) w (cloud p lane name v.1) := by
  ext i
  constructor
  · rintro ⟨_, hh, rfl⟩
    obtain ⟨⟨e, j⟩, hj, rfl⟩ := List.mem_map.mp hh
    have he : (H.pad u).route.via e j = v := by simpa only [Finset.mem_toList, Script.visits, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    have hv : touches G v.1 e := by rw [← he]; apply via_root
    exact ⟨_, ⟨e, hv, rfl⟩, j, (map_via H u lane p name w e (hf e hv) j).symm.trans
      (congrArg (Prod.map name id) he), rfl⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, j, hj, rfl⟩
    have e' := (map_via H u lane p name w e (hf e he) j).trans hj
    have eq : (H.pad u).route.via e j = v := Prod.ext
      (hs.ends e he (via_root H u e j) (congrArg Prod.fst e')) (congrArg (fun t : Relay X d => t.2) e')
    refine ⟨Script.ends (H.pad u).route ⟨e, j⟩, List.mem_map_of_mem ?_, rfl⟩
    simpa only [Finset.mem_toList, Script.visits, Finset.mem_filter, Finset.mem_univ, true_and] using eq

theorem policy_routed (hu : Unique G lane) (v : Node G.V d) (hs : Same name (root v))
    (hf : ∀ e, touches G (root v) e → Follows H name w e) :
    policy ((p.pad u).route (H.pad u).route) (layer H u lane) v =
      routePolicy (lift name v) w (cloud p lane name (root v)) (policy p lane (root v)) := by
  cases v with
  | inl v =>
    have eq : ((p.reads v).map (Script.endpoint (H.pad u).route v)).map (layer H u lane) =
        ((p.reads v).map lane).map (endpoint (name v) (cloud p lane name v)) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left (fun i hi => endpoint_eq H u lane p name hu v hs i (p.incident _ _ hi))
    funext x y f
    change operation (p.program v) (((p.reads v).map (Script.endpoint (H.pad u).route v)).map _) x y f = _
    rw [eq, operation_reindex]
    rfl
  | inr v =>
    change operation checkPairs ((pairs (Script.matched (H.pad u).route v)).map (layer H u lane)) = _
    rw [reindex_pairs, through_eq H u lane p name w v hs hf]
    rfl

end Unification.OmegaNetworks.Compression.Sphere.Print
end
