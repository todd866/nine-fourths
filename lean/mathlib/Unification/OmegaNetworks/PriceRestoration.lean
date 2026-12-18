-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceTethers
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Routing exceptional units through their two contact trees

Descend to the tip assigned to the destination, cross its unique link,
then climb to the receiving terminal. The group label stays fixed.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Detour

variable {w : ℕ} {X : Type}
local notation "L" => Nat.clog 2 w

def steps (w : ℕ) := 2 * Nat.clog 2 w + 3

private def arm (x : X) (pin : Fin w) (k : ℕ) : Hub X w :=
  if k ≤ L then .inr (x, Tree.climb pin k) else .inl x

private theorem owner_arm (x : X) (pin : Fin w) (k : ℕ) : owner (arm x pin k) = x := by
  unfold arm
  split_ifs <;> rfl

private theorem arm_inj (x : X) (pin : Fin w) {i j : ℕ} (hi : i ≤ L + 1) (hj : j ≤ L + 1)
    (he : arm x pin i = arm x pin j) : i = j := by
  unfold arm at he
  split_ifs at he with h h'
  · have eq := (Prod.mk.inj (Sum.inr.inj he)).2
    exact congrArg Fin.val (Tree.climb_injective pin (a₁ := ⟨i, by omega⟩)
      (a₂ := ⟨j, by omega⟩) eq)
  · omega

namespace Switch
variable (sw : Switch X w) {x y : X}

private theorem arm_adj [Fintype X] (x : X) (pin : Fin w) {i : ℕ} (hi : i ≤ L) :
    arm x pin (i + 1) ∈ sw.adj (arm x pin i) := by
  rcases hi.eq_or_lt with rfl | hi
  · apply sw.adj_symm
    simp [arm]
  · rw [arm, arm, ite_eq_left hi.le, ite_eq_left (by omega)]
    exact sw.adj_inner _ (Tree.climb_adj _ hi)

def path (hx : y ∈ sw.near x) (i : ℕ) : Hub X w :=
  if i ≤ L + 1 then arm x (sw.pin x ⟨y, hx⟩) (L + 1 - i)
  else arm y (sw.pin y ⟨x, sw.sym _ _ hx⟩) (i - (L + 2))

@[simp] theorem path_zero (hx : y ∈ sw.near x) : sw.path hx 0 = .inl x := by simp [path, arm]

@[simp] theorem path_last (hx : y ∈ sw.near x) : sw.path hx (steps w) = .inl y := by
  unfold path steps arm
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem path_adj [Fintype X] (hx : y ∈ sw.near x) {i : ℕ} (hi : i < steps w) :
    sw.path hx (i + 1) ∈ sw.adj (sw.path hx i) := by
  unfold steps at hi
  simp only [path]
  rcases lt_trichotomy i (L + 1) with h | rfl | h
  · rw [ite_eq_left h.le, ite_eq_left (by omega), show L + 1 - i = L + 1 - (i + 1) + 1 by omega]
    exact sw.adj_symm _ _ (sw.arm_adj _ _ (by omega))
  · simpa [arm] using sw.adj_bridge x y hx
  · rw [ite_eq_right h.not_ge, ite_eq_right (by omega), show i + 1 - (L + 2) = i - (L + 2) + 1 by omega]
    exact sw.arm_adj _ _ (by omega)

/-- The endpoint owning an intermediate station. -/
def side (w i : ℕ) := decide (Nat.clog 2 w + 1 < i)

theorem path_owner (hx : y ∈ sw.near x) (i : ℕ) :
    owner (sw.path hx i) = if side w i then y else x := by
  by_cases h : i ≤ L + 1
  · simp [path, owner_arm, side, h, not_lt.mpr h]
  · simp [path, owner_arm, side, h, lt_of_not_ge h]

theorem path_inj (hx : y ∈ sw.near x) {i j : ℕ} (hi : i ≤ steps w) (hj : j ≤ steps w)
    (hs : side w i = side w j) (he : sw.path hx i = sw.path hx j) : i = j := by
  unfold steps at hi hj
  have iff : i ≤ L + 1 ↔ j ≤ L + 1 := by
    have : L + 1 < i ↔ L + 1 < j := by simpa [side] using hs
    omega
  unfold path at he
  by_cases h : i ≤ L + 1
  · rw [ite_eq_left h, ite_eq_left (iff.mp h)] at he
    have := arm_inj _ _ (by omega) (by omega) he
    omega
  · rw [ite_eq_right h, ite_eq_right (mt iff.mpr h)] at he
    have := arm_inj _ _ (by omega) (by omega) he
    omega

variable {U G : Type} (group : U → G) (ends : U → Bool → X)
  (h : ∀ u, ends u true ∈ sw.near (ends u false))

def route (p : Fin (steps w) × U) : (G × Hub X w) × (G × Hub X w) :=
  ((group p.2, sw.path (h p.2) p.1.val), (group p.2, sw.path (h p.2) (p.1.val + 1)))

theorem route_adj [Fintype X] (p : Fin (steps w) × U) :
    (sw.route group ends h p).1.1 = (sw.route group ends h p).2.1 ∧
    (sw.route group ends h p).2.2 ∈ sw.adj (sw.route group ends h p).1.2 :=
  ⟨rfl, sw.path_adj (h p.2) p.1.isLt⟩

def rule [Fintype X] [Fintype U] [Fintype G] (K : Type) [Field K] :
    Spectral.Packet.Rule K (fun u => ((group u, Sum.inl (ends u false)), (group u, Sum.inl (ends u true))))
      (fun _ : Unit => sw.route group ends h) :=
  (Spectral.Packet.Rule.path K (fun i u => (group u, sw.path (h u) i)) (steps w)).congr
    (by simp only [path_zero, path_last]) rfl

theorem packet [Fintype X] [Fintype U] [Fintype G] (K : Type) [Field K] :
    Spectral.Packet K (fun u => ((group u, Sum.inl (ends u false)), (group u, Sum.inl (ends u true))))
      (fun _ : Unit => sw.route group ends h) :=
  (sw.rule group ends h K).packet

open scoped Classical

/-- Each station on an arm is visited at most once. Count both wire
incidences at a visit, even when both ends have the same owner. -/
theorem route_degree [Fintype U] (z : G × Hub X w) :
    degree (sw.route group ends h) z ≤ 2 *
      degree (fun u => ((group u, ends u false), (group u, ends u true))) (z.1, owner z.2) := by
  let v := (z.1, owner z.2)
  let f (u : U) (s : Bool) := (group u, ends u s)
  let k := degree (fun u => (f u false, f u true)) v
  have each (n : ℕ) (hn : n ≤ 1) :
      Fintype.card {p : Fin (steps w) × U //
        (group p.2, sw.path (h p.2) (p.1.val + n)) = z} ≤ k := by
    let S := {p : Fin (steps w) × U // (group p.2, sw.path (h p.2) (p.1.val + n)) = z}
    let T := {s : U × Bool // f s.1 s.2 = v}
    have hv (p : S) : f p.val.2 (side w (p.val.1.val + n)) = v := by
      unfold v
      refine Eq.trans ?_ (congrArg (fun a => (a.1, owner a.2)) p.property)
      simp only [path_owner]
      cases side w (p.val.1.val + n) <;> rfl
    let index (p : S) : T := ⟨(p.val.2, side w (p.val.1.val + n)), hv p⟩
    have hi : Function.Injective index := by
      rintro ⟨⟨i, u⟩, hu⟩ ⟨⟨j, u'⟩, hu'⟩ e
      obtain ⟨he, hs⟩ := Prod.mk.inj (congrArg Subtype.val e)
      change u = u' at he
      subst u'
      have t := congrArg Prod.snd (hu.trans hu'.symm)
      have ht : i.val + n = j.val + n := sw.path_inj (h u) (by omega) (by omega) hs t
      have : i = j := Fin.ext (by omega)
      subst j
      rfl
    have hk : Fintype.card T = k := by
      simp only [T, k, degree, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
        Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
      exact add_comm _ _
    exact (Fintype.card_le_of_injective index hi).trans_eq hk
  rw [two_mul]
  unfold degree
  convert! Nat.add_le_add (each 0 (by decide)) (each 1 (by decide)) using 1
  congr! 3

end Switch
end Unification.OmegaNetworks.Compression.Packing.Detour
end

/-!
# Routing tethers between frozen members and the core

A short splitting tree may carry the whole frozen charge. The long
addressing trees carry only the load of a single outlet or core endpoint.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Tether
open scoped Classical
open Finset

variable {V G I : Type} {r s w : ℕ} (sw : Detour.Switch (End V r s) w)

/-- Each tether bit has its own index, even when many bits take one route. -/
structure Plan (G I : Type) where
  group : I → G
  dst : I → V
  src : I → V × Fin r
  pin : I → Fin s
  ok : ∀ i, Sum.inr (src i, Tree.tip (pin i)) ∈ sw.near (.inl (dst i))

namespace Plan
variable {sw} (P : Plan sw G I)

abbrev Wire (s w : ℕ) (I : Type) := (Fin (Detour.steps w) × I) ⊕ (Fin (Nat.clog 2 s) × I)

def ends (i : I) (t : Bool) : End V r s :=
  if t then .inr (P.src i, Tree.tip (P.pin i)) else .inl (P.dst i)

def terminal (i : I) : G × Host V r s w := (P.group i, core (P.dst i))
def frozen (i : I) : G × Host V r s w := (P.group i, member (P.src i))
def climb (k : ℕ) (i : I) : G × Host V r s w :=
  (P.group i, .inl (.inr (P.src i, Tree.climb (P.pin i) k)))

def cold := sw.route P.group P.ends P.ok
def hot (q : Fin (Nat.clog 2 s) × I) := (P.climb q.1.val q.2, P.climb (q.1.val + 1) q.2)
def supply := Sum.elim P.cold P.hot

variable [Fintype V]

theorem support (C : V → Finset V) (e : Wire s w I) :
    (P.supply e).1.1 = (P.supply e).2.1 ∧ (P.supply e).2.2 ∈ adj sw C (P.supply e).1.2 := by
  cases e with
  | inl e => exact ⟨rfl, mem_union_left _ (sw.route_adj P.group P.ends P.ok e).2⟩
  | inr e => exact ⟨rfl, branch_adj sw C (P.src e.2) (Tree.climb_adj (P.pin e.2) e.1.isLt)⟩

variable [Fintype I] [Fintype G]

theorem packet (F : Type) [Field F] :
    Spectral.Packet F (fun i => (P.terminal i, P.frozen i)) (fun _ : Unit => P.supply) := by
  have hc := sw.packet P.group P.ends P.ok F
  have hh := Spectral.Packet.path F P.climb (Nat.clog 2 s)
  have h : Spectral.Packet F (fun i => ((P.group i, Sum.inl (P.ends i true)), P.frozen i))
      (fun _ : Unit => P.hot) := by
    unfold frozen member hot
    simpa only [climb, ends, ite_true, Tree.climb_zero, Tree.climb_top] using hh
  exact hc.series h

theorem cardinality : Fintype.card (Wire s w I) =
    (Detour.steps w + Nat.clog 2 s) * Fintype.card I := by simp [Wire, add_mul]

end Plan
end Unification.OmegaNetworks.Compression.Packing.Tether
end

/-! # Squared arity on the short splitting trees -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

variable {V G I T : Type} [Fintype I]

private theorem sum_fiber_card [Fintype T] (f : I → T) :
    ∑ i, Fintype.card {j // f j = f i} = ∑ t, (Fintype.card {j // f j = t}) ^ 2 := by
  let n t := Fintype.card {j // f j = t}
  change ∑ i, n (f i) = ∑ t, n t ^ 2
  rw [← Fintype.sum_fiberwise f]
  apply sum_congr rfl
  intro t _
  have he (i : {i // f i = t}) : n (f i.val) = n t := congrArg n i.property
  simp only [he, sum_const, card_univ, Nat.nsmul_eq_mul, pow_two]
  rfl

namespace Tether.Plan
variable {r s w : ℕ} {sw : Detour.Switch (End V r s) w}
  (P : Plan sw G I) (f : I → T)
  (sep : ∀ i j, P.group i = P.group j → P.src i = P.src j → f i = f j)

include sep

/-- All paths visiting a vertex of a splitting tree come from one
frozen tensor. Each contributes at most two incidences there. -/
theorem hot_at (i : I) (k : ℕ) :
    degree P.hot (P.climb k i) ≤ 2 * Fintype.card {j // f j = f i} := by
  have once (n : ℕ) (hn : n ≤ 1) :
      Fintype.card {e : Fin (Nat.clog 2 s) × I // P.climb (e.1.val + n) e.2 = P.climb k i}
        ≤ Fintype.card {j // f j = f i} := by
    let A := {e : Fin (Nat.clog 2 s) × I // P.climb (e.1.val + n) e.2 = P.climb k i}
    have hlabel (a : A) : f a.val.2 = f i := by
      have he := a.property
      simp only [climb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at he
      exact sep _ _ he.1 he.2.1
    let send (a : A) : {j // f j = f i} := ⟨a.val.2, hlabel a⟩
    apply Fintype.card_le_of_injective send
    rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ he
    have eq : j = l := congrArg Subtype.val he
    subst l
    have hc := ha.trans hb.symm
    simp only [climb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, true_and] at hc
    have e := Tree.climb_injective (P.pin j) (a₁ := ⟨a.val + n, by omega⟩)
      (a₂ := ⟨b.val + n, by omega⟩) hc
    have : a = b := Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
    subst b
    rfl
  rw [two_mul]
  unfold degree
  convert! Nat.add_le_add (once 0 (by decide)) (once 1 le_rfl) using 1

variable [Fintype V] [Fintype G] [Fintype T]

/-- Only the short splitting-tree depth multiplies the frozen square
budget. It is independent of the full host degree. -/
theorem hot_squares :
    ∑ z, (degree P.hot z) ^ 2 ≤ 4 * Nat.clog 2 s * ∑ t, (Fintype.card {i // f i = t}) ^ 2 := by
  simp_rw [pow_two (degree P.hot _)]
  rw [weighted_degree, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _k : Fin (Nat.clog 2 s), ∑ i, 4 * Fintype.card {j // f j = f i} := by
      refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
      have := P.hot_at f sep i k.val
      have := P.hot_at f sep i (k.val + 1)
      change degree P.hot (P.climb k.val i) + degree P.hot (P.climb (k.val + 1) i) ≤ _
      omega
    _ = _ := by rw [← mul_sum, sum_fiber_card]; simp [mul_assoc, mul_left_comm]

omit [Fintype V] [Fintype G] [Fintype T] in
theorem hot_max (B : ℝ) (hb : 0 ≤ B) (hB : ∀ t, Fintype.card {j // f j = t} ≤ B)
    (z : G × Host V r s w) : degree P.hot z ≤ 2 * B := by
  by_cases hz : ∃ i k, P.climb k i = z
  · obtain ⟨i, k, rfl⟩ := hz
    have hd : (degree P.hot (P.climb k i) : ℝ) ≤ 2 * Fintype.card {j // f j = f i} := by
      exact_mod_cast P.hot_at f sep i k
    exact hd.trans (mul_le_mul_of_nonneg_left (hB _) (by norm_num))
  · push Not at hz
    simp [degree_sum, arityCost, hot, hz, hb]

omit sep [Fintype V] [Fintype G] [Fintype T] in
/-- A single outlet serves a single core destination. Thus both sides
of any cold route satisfy the same core load bound. -/
theorem cold_max (B : ℝ) (hb : 0 ≤ B)
    (dst : ∀ g v, Fintype.card {i // P.group i = g ∧ P.dst i = v} ≤ B)
    (dest : ∀ i j, P.group i = P.group j → P.src i = P.src j → P.pin i = P.pin j → P.dst i = P.dst j)
    (z : G × Host V r s w) : degree P.cold z ≤ 2 * B := by
  let a i := ((P.group i, P.ends i false), (P.group i, P.ends i true))
  have bound (g : G) (v : End V r s) : degree a (g, v) ≤ B := by
    cases v with
    | inl v =>
      simpa [degree_sum, arityCost, a, ends, sum_boole, Fintype.card_subtype] using dst g v
    | inr v =>
      by_cases he : ∃ i, P.group i = g ∧ (P.src i, Tree.tip (P.pin i)) = v
      · obtain ⟨i, hi, hv⟩ := he
        have hd : degree a (g, .inr v) ≤ Fintype.card {j // P.group j = g ∧ P.dst j = P.dst i} := by
          rw [degree_sum, Fintype.card_subtype, card_eq_sum_ones, sum_filter]
          refine sum_le_sum fun j _ => ?_
          by_cases hj : P.group j = g ∧ (P.src j, Tree.tip (P.pin j)) = v
          · obtain ⟨e, p⟩ := Prod.mk.inj (hj.2.trans hv.symm)
            have := dest j i (hj.1.trans hi.symm) e (Tree.tip_injective p)
            simp [arityCost, a, ends, hj.1, hj.2, this]
          · simp [arityCost, a, ends, hj]
        exact (Nat.cast_le.mpr hd).trans (dst _ _)
      · have hn (i : I) : ¬(P.group i = g ∧ (P.src i, Tree.tip (P.pin i)) = v) :=
          fun h => he ⟨i, h⟩
        simp [degree_sum, arityCost, a, ends, hn, hb]
  have h : (degree P.cold z : ℝ) ≤ 2 * degree a (z.1, Detour.owner z.2) := by
    exact_mod_cast sw.route_degree P.group P.ends P.ok z
  exact h.trans (mul_le_mul_of_nonneg_left (bound _ _) (by norm_num))

end Tether.Plan
end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Indexing frozen members and tether outlets

A positive load floor and a bound on the total load at a site give a
bound on the required slots. One outlet per distinct core destination
suffices. Thus a group of parallel bits is never split.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Tether
open Finset
open scoped Classical

variable {I T V : Type} [Fintype I]

/-- Number the occupants of each location without conflicts. -/
theorem number (loc : I → V) (l : I → ℝ) (b : ℝ) (hb : 0 < b)
    (lo : ∀ i, b ≤ l i) (r : ℕ) (hi : ∀ v, push loc l v ≤ r * b) :
    ∃ t : I → Fin r, Function.Injective (fun i => (loc i, t i)) := by
  have slots (v : V) : Nonempty ({i // loc i = v} ↪ Fin r) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.cast_le (α := ℝ)]
    apply le_of_mul_le_mul_right _ hb
    calc
      _ = push loc (fun _ => b) v := by
        rw [push, ← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_subtype]
      _ ≤ push loc l v := push_le_push loc lo v
      _ ≤ _ := hi v
  let p := fun v => Classical.choice (slots v)
  let t i := p (loc i) ⟨i, rfl⟩
  have aux i v (he : loc i = v) : t i = p v ⟨i, he⟩ := by subst v; rfl
  refine ⟨t, fun i j h => ?_⟩
  obtain ⟨e, h⟩ := Prod.mk.inj h
  rw [aux i _ e, aux j _ rfl] at h
  exact congrArg Subtype.val ((p _).injective h)

/-- Bits of a frozen member have the same outlet exactly when they
have the same core destination. -/
theorem outlets (f : I → T) (v : I → V) (b : ℝ) (hb : 0 < b)
    (lo : ∀ i, b ≤ Fintype.card {j // f j = f i ∧ v j = v i})
    (s : ℕ) (hi : ∀ t, Fintype.card {i // f i = t} ≤ s * b) :
    ∃ pin : I → Fin s, ∀ i j, f i = f j → (pin i = pin j ↔ v i = v j) := by
  let A := Set.range (fun i => (f i, v i))
  let e (i : I) : A := ⟨(f i, v i), i, rfl⟩
  let wt := push e (fun _ => 1)
  let owner (p : A) := p.val.1
  have hw (p : A) : b ≤ wt p := by
    obtain ⟨i, hi⟩ := p.property
    have he : e i = p := Subtype.ext hi
    rw [← he]
    have eq (j : I) : e j = e i ↔ f j = f i ∧ v j = v i := by
      rw [Subtype.ext_iff]
      simp only [e, Prod.mk.injEq]
    simpa only [wt, push, eq, sum_boole, Fintype.card_subtype] using lo i
  have cap t : push owner wt t ≤ s * b := by
    unfold wt
    rw [push_comp]
    change push f (fun _ => 1) t ≤ _
    simpa only [push, sum_boole, Fintype.card_subtype] using hi t
  obtain ⟨p, hp⟩ := number owner wt b hb hw s cap
  refine ⟨p ∘ e, fun i j he => ⟨fun h => ?_, fun h => congrArg p (Subtype.ext (Prod.ext he h))⟩⟩
  exact congrArg (fun z : A => z.val.2) (hp (show (owner (e i), p (e i)) = _ from Prod.ext he h))

end Unification.OmegaNetworks.Compression.Packing.Tether
end

/-! # Restoring individual frozen members on the common host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.HostNet
open Finset
open scoped Classical

variable {F T : Type} {x y : Wire} {h u : ℕ} {L : Fringe x y T} (G : HostNet F L h u)

def far (i : slots x ⊕ slots y) := G.units.place (portEnd G.diagram i)

/-- Parallel tether bits from one frozen tensor to a core occurrence. -/
def parallelBits (i : slots x ⊕ slots y) :=
  letI : DecidableEq (G.V × Cell h) := Classical.typeDecidableEq _
  Fintype.card {j // L.tensor j = L.tensor i ∧ G.far j = G.far i}

theorem Preserves.parallelBits {h' u' : ℕ} {Q : HostNet F L h' u'} (hq : G.Preserves Q)
    (i : slots x ⊕ slots y) : G.parallelBits i ≤ Q.parallelBits i := by
  obtain ⟨o, _, ho, _⟩ := hq
  simp only [HostNet.parallelBits, Fintype.card_subtype]
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, (ho j).trans ((congrArg o hj.2).trans (ho i).symm)⟩

structure Restore (D r s : ℕ) where
  degree : ∀ v, (G.N v).card ≤ D
  slot : T → Fin r
  unique : Function.Injective (fun t => (G.park t, slot t))
  pin : slots x ⊕ slots y → Fin s
  outlet : ∀ i j, L.tensor i = L.tensor j → (pin i = pin j ↔ G.far i = G.far j)
  pins : ∀ x, ↥(Tether.near G.N r s x) ↪ Fin (Tether.width D r s) :=
    (Detour.switch (Tether.near G.N r s) (Tether.near_symm G.N G.ns)
      (Tether.near_card G.N D degree)).pin

theorem restore [Fintype T] (D r s : ℕ) (B b : ℝ) (hb : 0 < b)
    (host : G.Bounded 3 D B) (member_cap : B ≤ L.scale * (r * b))
    (charges : ∀ t, b ≤ L.charge t ∧ L.charge t ≤ s * b)
    (contacts : ∀ i, b ≤ G.parallelBits i) : Nonempty (G.Restore D r s) := by
  have upper (v : G.V × Cell h) : push G.park L.charge v ≤ r * b := by
    apply le_of_mul_le_mul_left _ L.pos
    refine le_trans ?_ ((host.2.2 v.1 v.2).trans member_cap)
    change _ ≤ (G.tetherLoad v : ℝ) + degree G.pair v * (u : ℝ) +
      L.scale * push G.park L.charge v + G.rate * G.past v
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg G.rate_nonneg (Nat.cast_nonneg _)))
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨p, hp⟩ := Tether.number G.park L.charge b hb (fun t => (charges t).1) r upper
  obtain ⟨pin, hit⟩ := Tether.outlets L.tensor G.far b hb contacts s
    (fun t => (L.cover t).trans (charges t).2)
  exact ⟨{ degree := host.2.1, slot := p, unique := hp, pin := pin, outlet := hit }⟩

namespace Restore
variable {G} {D r s : ℕ} (A : G.Restore D r s)
local notation "W" => Tether.width D r s

abbrev Space (_ : G.Restore D r s) := Tether.Host G.V r s W

def sw : Detour.Switch (Tether.End G.V r s) W :=
  ⟨Tether.near G.N r s, Tether.near_symm G.N G.ns, A.pins⟩

def plan : Tether.Plan A.sw (Cell h) (slots x ⊕ slots y) where
  group i := (G.far i).2
  dst i := (G.far i).1
  src i := ((G.park (L.tensor i)).1, A.slot (L.tensor i))
  pin := A.pin
  ok i := mem_image_of_mem _ (mem_product.mpr
    ⟨mem_product.mpr ⟨(G.tether i).2.2, mem_univ _⟩, mem_univ _⟩)

def toCore (z : G.V × Cell h) : Cell h × A.Space := (z.2, Tether.core z.1)

theorem core_injective : Function.Injective A.toCore := by
  intro p q he
  simp only [toCore, Tether.core, Prod.mk.injEq, Sum.inl.injEq] at he
  exact Prod.ext he.2 he.1

def toFrozen (t : T) : Cell h × A.Space :=
  ((G.park t).2, Tether.member ((G.park t).1, A.slot t))

theorem frozen_injective : Function.Injective A.toFrozen := by
  intro p q he
  simp only [toFrozen, Tether.member, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, and_true] at he
  exact A.unique (Prod.ext (Prod.ext he.2.1 he.1) he.2.2)

theorem frozen_eq (i : slots x ⊕ slots y) : A.plan.frozen i = A.toFrozen (L.tensor i) :=
  Prod.ext (G.tether i).2.1 rfl

theorem sep (i j : slots x ⊕ slots y) (hg : A.plan.group i = A.plan.group j)
    (hs : A.plan.src i = A.plan.src j) : L.tensor i = L.tensor j := by
  apply A.frozen_injective
  rw [← frozen_eq, ← frozen_eq, Tether.Plan.frozen, Tether.Plan.frozen, hg, hs]

variable [Fintype T]

omit [Fintype T] in
theorem hot_max (B : ℝ) (hB : 0 ≤ B) (hc : ∀ t, L.charge t ≤ B) (z : Cell h × A.Space) :
    Packing.degree A.plan.hot z ≤ 2 * B :=
  A.plan.hot_max L.tensor A.sep B hB (fun t => (L.cover t).trans (hc t)) z

theorem hot_squares : (∑ z, (Packing.degree A.plan.hot z : ℝ) ^ 2) ≤
    4 * Nat.clog 2 s * ∑ t, (L.charge t) ^ 2 := by
  have h := A.plan.hot_squares L.tensor A.sep
  have h' : (∑ z, (Packing.degree A.plan.hot z : ℝ) ^ 2) ≤
      4 * Nat.clog 2 s * ∑ t, (Fintype.card {i // L.tensor i = t} : ℝ) ^ 2 := by
    exact_mod_cast h
  exact h'.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (L.cover t) 2) (by positivity))

theorem cold_max (B : ℝ) (hb : 0 ≤ B) (host : G.Bounded 3 D B) (z : Cell h × A.Space) :
    Packing.degree A.plan.cold z ≤ 2 * B := by
  apply A.plan.cold_max B hb _ _ z
  · intro i v
    have ht : (G.tetherLoad (v, i) : ℝ) ≤ B := le_trans (le_add_of_nonneg_right (by positivity))
      ((G.core_le_load v i).trans (host.2.2 v i))
    rw [tetherLoad, port_load] at ht
    simpa [plan, far, push, Prod.ext_iff, and_comm, sum_boole, Fintype.card_subtype] using ht
  · intro i j hg hs hp
    exact congrArg Prod.fst ((A.outlet i j (A.sep i j hg hs)).mp hp)

end Restore
end Unification.OmegaNetworks.Compression.Packing.HostNet
end

/-!
# Restoring the frozen border and the degree-four support

Keep the core wires and realize the tethers by one exact packet.
The orientation of each old incidence is retained. Exterior bits
are never identified, even when frozen members share a parking site.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.HostNet.Restore
open scoped Classical
open Spectral

variable {F T : Type} {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)

abbrev Wires (_ : G.Restore D r s) :=
  Tether.Plan.Wire s (Tether.width D r s) (slots x ⊕ slots y) ⊕ G.diagram.E

def owner : G.diagram.V ⊕ T → Cell h × A.Space :=
  Sum.elim (A.toCore ∘ G.units.place) A.toFrozen

def oldCore (e : G.diagram.E) :=
  (A.toCore (G.units.place (G.diagram.source e)), A.toCore (G.units.place (G.diagram.target e)))

def supply : A.Wires → (Cell h × A.Space) × (Cell h × A.Space) :=
  Sum.elim A.plan.supply A.oldCore

def adj : A.Space → Finset A.Space := Tether.adj A.sw G.C

theorem support (e : A.Wires) :
    (A.supply e).1.1 = (A.supply e).2.1 ∧ (A.supply e).2.2 ∈ A.adj (A.supply e).1.2 := by
  cases e with
  | inl e => exact A.plan.support G.C e
  | inr e =>
    simp only [supply, Sum.elim_inr, oldCore, G.units.left, G.units.right, toCore, true_and]
    exact Tether.core_adj _ _ (G.edge _)

variable [Fintype T] [Field F] (B : Border F T a b x y) (hB : L.tensor = B.tensor)

def demands (e : (B.attach G.diagram).E) :=
  (A.owner ((B.attach G.diagram).source e), A.owner ((B.attach G.diagram).target e))

include hB in
theorem packet : Packet F (A.demands B) (fun _ : Unit => A.supply) := by
  let flip : slots x ⊕ slots y → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have ht := (A.plan.packet F).orient flip
  have hp := ((ht.keep A.oldCore).place (Sum.elim id id)).reindex
    (Equiv.sumComm G.diagram.E (slots x ⊕ slots y))
  convert hp using 1
  · funext e
    rcases e with e | i | j
    · rfl
    · change (A.plan.terminal (.inl i), A.toFrozen (B.tensor (.inl i))) =
        (A.plan.terminal (.inl i), A.plan.frozen (.inl i))
      rw [A.frozen_eq, hB]
    · change (A.toFrozen (B.tensor (.inr j)), A.plan.terminal (.inr j)) =
        (A.plan.frozen (.inr j), A.plan.terminal (.inr j))
      rw [A.frozen_eq, hB]
  · funext _ e
    cases e <;> rfl

omit [Field F] in
private theorem aligned :
    (B.attach G.diagram).Aligned (fun _ : Unit => A.owner) (fun _ => id) (A.demands B) :=
  fun _ _ => ⟨rfl, rfl⟩

abbrev graph : Diagram F a b :=
  (B.attach G.diagram).replaced (A.packet B hB).rule (fun _ => A.owner) (fun _ => id) ()

theorem eval : (A.graph B hB).eval = (B.attach G.diagram).eval := by
  funext x y
  simpa only [Fintype.sum_unique] using
    (B.attach G.diagram).eval_replaced (A.packet B hB).rule (fun _ => A.owner) (fun _ => id) x y

theorem supported (e : (A.graph B hB).E) :
    let p := (A.graph B hB).source e
    let q := (A.graph B hB).target e
    p.1 = q.1 ∧ q.2 ∈ A.adj p.2 := by
  obtain ⟨i, rfl⟩ := ((B.attach G.diagram).cutEdges (A.packet B hB).rule
    (fun _ => A.owner) (fun _ => id) (A.aligned B) ()).surjective e
  exact A.support i.val

theorem arity (p : Cell h × A.Space) :
    (A.graph B hB).arity p ≤ exterior (B.attach G.diagram) A.owner p + Packing.degree A.supply p :=
  (B.attach G.diagram).arity_replaced (A.packet B hB).rule (fun _ => A.owner) (fun _ => id)
    (A.aligned B) () p

end Unification.OmegaNetworks.Compression.Packing.HostNet.Restore
end

/-! # Total load and squared load after restoring bounded degree -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

variable {V W : Type} [Fintype V] {f : V → W}

private theorem push_inj (hf : Function.Injective f) (l : V → ℝ) (v : V) :
    push f l (f v) = l v := by simp [push, hf.eq_iff]

private theorem push_zero (l : V → ℝ) {w : W} (hw : w ∉ Set.range f) :
    push f l w = 0 := by
  have hn v : f v ≠ w := fun h => hw ⟨v, h⟩
  simp [push, hn]

private theorem push_sq (hf : Function.Injective f) (l : V → ℝ) (w : W) :
    (push f l w) ^ 2 = push f (fun v => (l v) ^ 2) w := by
  by_cases h : w ∈ Set.range f
  · obtain ⟨v, rfl⟩ := h
    rw [push_inj hf, push_inj hf]
  · rw [push_zero _ h, push_zero _ h]; norm_num

namespace HostNet.Restore

variable {F T : Type} [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)

/-- Charge every parked member and all incident supply bits, also when
coarsening makes some of those bits internal to a site. -/
def charge (p : Cell h × A.Space) := push A.toFrozen L.charge p + Packing.degree A.supply p

theorem charge_nonneg (p : Cell h × A.Space) : 0 ≤ A.charge p :=
  add_nonneg (push_nonneg _ _ L.nonneg _) (Nat.cast_nonneg _)

theorem exterior_covers (B : Border F T a b x y)
    (cap : ∀ t, ((B.attach G.diagram).arity (.inr t) : ℝ) ≤ L.charge t)
    (p : Cell h × A.Space) : exterior (B.attach G.diagram) A.owner p ≤ push A.toFrozen L.charge p := by
  let H := B.attach G.diagram
  let f : slots a ⊕ slots b → T :=
    Sum.elim (fun i => (B.src.symm (.inl i)).1) (fun j => (B.dst.symm (.inl j)).1)
  have hf : portEnd H = Sum.inr ∘ f := by funext q; cases q <;> rfl
  have bound (t : T) : push f (fun _ => 1) t ≤ L.charge t := by
    have hi := site_arity H id (.inr t)
    rw [port_load, hf] at hi
    have bit : push f (fun _ => 1) t ≤ (H.arity (.inr t) : ℝ) := by
      rw [show (H.arity (.inr t) : ℝ) = push id (fun i => (H.arity i : ℝ)) (.inr t)
        by exact (push_inj Function.injective_id (fun i => (H.arity i : ℝ)) (.inr t)).symm, hi]
      have eq : push (id ∘ Sum.inr ∘ f) (fun _ => 1) (Sum.inr t : H.V) =
          push f (fun _ => 1) t := by simp only [push, Function.comp_apply, id_eq, Sum.inr.injEq]
      rw [eq]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact bit.trans (cap t)
  change (exterior H A.owner p : ℝ) ≤ _
  rw [port_load, hf]
  change push (A.toFrozen ∘ f) (fun _ => 1) p ≤ _
  rw [← push_comp]
  exact push_le_push A.toFrozen bound p

theorem charge_covers [Field F] (B : Border F T a b x y) (he : L.tensor = B.tensor)
    (cap : ∀ t, ((B.attach G.diagram).arity (.inr t) : ℝ) ≤ L.charge t)
    (p : Cell h × A.Space) : (A.graph B he).arity p ≤ A.charge p := by
  have outside := A.exterior_covers B cap p
  have := Nat.cast_le (α := ℝ) |>.mpr (A.arity B he p)
  rw [Nat.cast_add] at this
  exact this.trans (add_le_add_left outside _)

theorem mass :
    ∑ p, A.charge p ≤ 2 * G.X +
      (1 + 2 * (Detour.steps (Tether.width D r s) + Nat.clog 2 s)) * L.Z := by
  have hc : Fintype.card G.diagram.E = G.X := by
    simp [X, Fintype.card_congr G.units.bits]
  rw [show (∑ p, A.charge p) = ∑ t, L.charge t + 2 * Fintype.card A.Wires by
    simp only [charge, sum_add_distrib, sum_push, ← Nat.cast_sum, sum_degree, Nat.cast_mul, Nat.cast_ofNat]]
  unfold Wires
  rw [Fintype.card_sum, Tether.Plan.cardinality, hc, Nat.cast_add, Nat.cast_mul, Nat.cast_add]
  have ht := mul_le_mul_of_nonneg_left L.tethers
    (show (0 : ℝ) ≤ Detour.steps (Tether.width D r s) + Nat.clog 2 s by positivity)
  have hp := L.reserve_nonneg
  unfold Fringe.Z at *
  linarith [L.reserve_nonneg]

omit [Fintype T] in
theorem core_degree (p : Cell h × A.Space) :
    (Packing.degree A.oldCore p : ℝ) = push A.toCore (fun v => (Packing.degree G.pair v : ℝ) * u) p := by
  let pair (e : G.diagram.E) := (G.units.place (G.diagram.source e), G.units.place (G.diagram.target e))
  have hh (z : G.V × Cell h) : Packing.degree pair z = Packing.degree G.pair z * u := by
    rw [← degree_bundle G.pair u z, degree_sum, degree_sum]
    exact Fintype.sum_equiv G.units.bits _ _ (fun e =>
      congrArg (arityCost z) (Prod.ext (G.units.left e) (G.units.right e)))
  change (Packing.degree (fun e => Prod.map A.toCore A.toCore (pair e)) p : ℝ) = _
  simp only [degree_map, hh, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_mul, push]

private def light (p : Cell h × A.Space) :=
  (Packing.degree A.oldCore p : ℝ) + Packing.degree A.plan.cold p

private theorem light_bound (B : ℝ) (hb : 0 ≤ B) (host : G.Bounded 3 D B)
    (p : Cell h × A.Space) : A.light p ≤ 3 * B := by
  have hc : (Packing.degree A.oldCore p : ℝ) ≤ B := by
    rw [core_degree]
    by_cases hx : p ∈ Set.range A.toCore
    · obtain ⟨⟨v, i⟩, rfl⟩ := hx
      rw [push_inj A.core_injective]
      exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
        ((G.core_le_load v i).trans (host.2.2 v i))
    · rw [push_zero _ hx]; exact hb
  unfold light
  linarith [A.cold_max B hb host p]

private theorem parts (p : Cell h × A.Space) :
    A.charge p = push A.toFrozen L.charge p + Packing.degree A.plan.hot p + A.light p := by
  simp only [charge, light, supply, Tether.Plan.supply, degree_partition, Nat.cast_add]
  ring

theorem maximum (B Q : ℝ) (hb : 0 ≤ B) (hq : 0 ≤ Q)
    (host : G.Bounded 3 D B) (hQ : ∀ t, L.charge t ≤ Q) (p : Cell h × A.Space) :
    A.charge p ≤ 3 * (B + Q) := by
  have hf : push A.toFrozen L.charge p ≤ Q := by
    by_cases h : p ∈ Set.range A.toFrozen
    · obtain ⟨t, rfl⟩ := h
      rw [push_inj A.frozen_injective]
      exact hQ _
    · rw [push_zero _ h]; exact hq
  rw [parts]
  linarith [A.hot_max Q hq hQ p, A.light_bound B hb host p]

/-- Full-degree routing contributes only a light-arity term. The large
frozen square budget is multiplied only by the short outlet depth. -/
theorem squares (B : ℝ) (hb : 0 ≤ B) (host : G.Bounded 3 D B) :
    ∑ p, (A.charge p) ^ 2 ≤ 3 * (1 + 4 * Nat.clog 2 s) * (∑ t, (L.charge t) ^ 2) +
      9 * B * ∑ p, A.charge p := by
  have point (p : Cell h × A.Space) : (A.charge p) ^ 2 ≤
      3 * ((push A.toFrozen L.charge p) ^ 2 + (Packing.degree A.plan.hot p : ℝ) ^ 2) + 9 * B * A.charge p := by
    let x := push A.toFrozen L.charge p
    let y : ℝ := Packing.degree A.plan.hot p
    let z := A.light p
    have hx : 0 ≤ x := push_nonneg _ _ L.nonneg _
    have hy : 0 ≤ y := Nat.cast_nonneg _
    have hz : 0 ≤ z := by unfold z light; positivity
    have he : A.charge p = x + y + z := A.parts p
    have ht : z ≤ 3 * B := A.light_bound B hb host p
    change (A.charge p) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2) + 9 * B * A.charge p
    rw [he]
    nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z),
      mul_nonneg hb hx, mul_nonneg hb hy, mul_le_mul_of_nonneg_right ht hz]
  have := sum_le_sum (fun p (_ : p ∈ univ) => point p)
  simp only [sum_add_distrib, ← mul_sum, push_sq A.frozen_injective, sum_push] at this
  linarith [A.hot_squares]

omit [Fintype T] in
private theorem repeated (b : ℝ) (units : b ≤ u) (contacts : ∀ i, b ≤ G.parallelBits i)
    (e : A.Wires) : b ≤ Fintype.card {i // A.supply i = A.supply e} := by
  let : DecidableEq (G.V × Cell h) := Classical.typeDecidableEq _
  rcases e with (⟨k, i⟩ | ⟨k, i⟩) | e
  · refine (contacts i).trans (Nat.cast_le.mpr ?_)
    unfold parallelBits
    let t (j : {j // L.tensor j = L.tensor i ∧ G.far j = G.far i}) :
        {e // A.supply e = A.supply (.inl (.inl (k, i)))} := ⟨.inl (.inl (k, j.val)), by
      have hh := (A.outlet _ _ j.property.1).mpr j.property.2
      simp only [supply, Tether.Plan.supply, Sum.elim_inl, Tether.Plan.cold, Detour.Switch.route,
        Tether.Plan.ends, plan, j.property.1, j.property.2, hh]⟩
    exact Fintype.card_le_of_injective t (by intro j l h; simpa [t, Subtype.ext_iff] using h)
  · refine (contacts i).trans (Nat.cast_le.mpr ?_)
    unfold parallelBits
    let t (j : {j // L.tensor j = L.tensor i ∧ G.far j = G.far i}) :
        {e // A.supply e = A.supply (.inl (.inr (k, i)))} := ⟨.inl (.inr (k, j.val)), by
      have hh := (A.outlet _ _ j.property.1).mpr j.property.2
      simp only [supply, Tether.Plan.supply, Sum.elim_inl, Sum.elim_inr, Tether.Plan.hot,
        Tether.Plan.climb, plan, j.property.1, j.property.2, hh]⟩
    exact Fintype.card_le_of_injective t (by intro j l h; simpa [t, Subtype.ext_iff] using h)
  · let t (j : Fin u) : {i // A.supply i = A.supply (.inr e)} :=
      ⟨.inr (G.units.bits.symm ((G.units.bits e).1, j)), by
        simp only [supply, Sum.elim_inr, oldCore, G.units.left, G.units.right, Equiv.apply_symm_apply]⟩
    have hi : Function.Injective t := by intro j l he; simpa [t, Subtype.ext_iff] using he
    refine units.trans (Nat.cast_le.mpr ?_)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective t hi

/-- Unoccupied sites have zero charge. Every other site carries at
least one whole original bundle or one surviving frozen member. -/
theorem floor (b : ℝ) (units : b ≤ u) (contacts : ∀ i, b ≤ G.parallelBits i)
    (frozen : ∀ t, b ≤ L.charge t) (p : Cell h × A.Space) :
    A.charge p = 0 ∨ b ≤ A.charge p := by
  unfold charge
  by_cases hf : p ∈ Set.range A.toFrozen
  · obtain ⟨t, rfl⟩ := hf
    rw [push_inj A.frozen_injective]
    exact .inr ((frozen t).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  rw [push_zero _ hf, zero_add]
  by_cases ha : ∃ e, (A.supply e).1 = p ∨ (A.supply e).2 = p
  · obtain ⟨e, he⟩ := ha
    refine .inr ((A.repeated b units contacts e).trans (Nat.cast_le.mpr ?_))
    rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, degree_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : A.supply i = A.supply e
    · rcases he with he|he <;> simp [h, arityCost, he]
    · simp [h]
  · push Not at ha
    left
    simp [degree_sum, arityCost, (ha _).1, (ha _).2]

end HostNet.Restore
end Unification.OmegaNetworks.Compression.Packing
end

/-! # Original tether multiplicities are lower bounds after cutting -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Freeze
open scoped Classical

variable {F : Type} {a b : Wire} {G : Diagram F a b} (Z : Freeze G)

private theorem parallel_tether (i : slots Z.x ⊕ slots Z.y) (e : G.E)
    (hs : G.source e = G.source (Z.tether i)) (ht : G.target e = G.target (Z.tether i)) :
    ∃ j, Z.tether j = e ∧ Z.border.tensor j = Z.border.tensor i ∧
      portEnd Z.core j = portEnd Z.core i := by
  cases i with
  | inl i =>
    have h : Z.frozen (G.target e) := ht.symm ▸ (Z.input i).property
    obtain ⟨j, hj⟩ := Z.input.surjective ⟨e, h⟩
    have eq : Z.tether (.inl j) = e := congrArg Subtype.val hj
    exact ⟨.inl j, eq, Subtype.ext ((congrArg G.target eq).trans ht),
      Subtype.ext ((congrArg G.source eq).trans hs)⟩
  | inr i =>
    have h : Z.frozen (G.source e) := hs.symm ▸ (Z.output i).property
    obtain ⟨j, hj⟩ := Z.output.surjective ⟨e, h⟩
    have eq : Z.tether (.inr j) = e := congrArg Subtype.val hj
    exact ⟨.inr j, eq, Subtype.ext ((congrArg G.source eq).trans hs),
      Subtype.ext ((congrArg G.target eq).trans ht)⟩

namespace Frame
variable {V : Type} [Fintype V] {h u : ℕ} {Z}
    (H : Z.Frame V h) (hu : 0 < u) (hd : Z.Divisible u)
    (L : Fringe Z.x Z.y Z.Fixed) (hL : L.tensor = Z.border.tensor)

theorem host_parallel
    (hw : ∀ v w, u ∣ Fintype.card {e // G.source e = v ∧ G.target e = w})
    (i : slots Z.x ⊕ slots Z.y) : u ≤ (H.host hu hd L hL).parallelBits i := by
  let Q := H.host hu hd L hL
  let W := {e // G.source e = G.source (Z.tether i) ∧ G.target e = G.target (Z.tether i)}
  have : Nonempty W := ⟨⟨Z.tether i, rfl, rfl⟩⟩
  have lower : u ≤ Fintype.card W := Nat.le_of_dvd Fintype.card_pos (hw _ _)
  refine lower.trans ?_
  choose j he ht hc using fun e : W => Z.parallel_tether i e.val e.property.1 e.property.2
  have far (e : W) : Q.far (j e) = Q.far i :=
    congrArg (fun v : Z.Core => H.place v.val) (hc e)
  let f (e : W) : {p // L.tensor p = L.tensor i ∧ Q.far p = Q.far i} :=
    ⟨j e, by rw [hL]; exact ht e, far e⟩
  have inj : Function.Injective f := by
    intro e e' eq
    exact Subtype.ext ((he e).symm.trans
      ((congrArg (fun p => Z.tether p.val) eq).trans (he e')))
  unfold HostNet.parallelBits
  convert! Fintype.card_le_of_injective f inj using 2

end Frame
end Unification.OmegaNetworks.Compression.Packing.Freeze
end

section
/-!
# The result of resetting a host

Group-prefixed endpoints keep distinct blocks independent. The common
host contains both core links and possible tethers. Width is measured
in the same unit before and after the reset.
-/

namespace Unification.OmegaNetworks.Compression.Packing

variable {V U : Type} [Fintype V] [Fintype U] {h : ℕ}

structure ResetResult (F : Type) [Field F] (a : ℕ) (N : V → Finset V)
    (src dst : U → V) (ix : U → Cell h) (l : V → Cell h → ℝ)
    (u B W : ℝ) (H D : ℕ) where
  vertex : Type
  wire : Type
  [fv : Fintype vertex]
  [fw : Fintype wire]
  core : vertex → Finset vertex
  full : vertex → Finset vertex
  core_symm : ∀ v w, w ∈ core v → v ∈ core w
  full_symm : ∀ v w, w ∈ full v → v ∈ full w
  sub : ∀ v, core v ⊆ full v
  core_degree : ∀ v, (core v).card ≤ 3
  full_degree : ∀ v, (full v).card ≤ D
  positions : Fintype.card vertex ≤ H * 2 ^ (h - a) * Fintype.card V
  le : a ≤ h
  mix : Cell h ≃ₗ[ZMod 2] Cell h
  owner : V × Cell h → Cell a × vertex
  origin : vertex → V
  uniform : ∃ (Y : Type) (_ : Fintype Y) (e : vertex ≃ V × Y), ∀ t, (e t).1 = origin t
  group : ∀ p, (owner p).1 = ancestor le (mix p.2)
  origin_owner : ∀ p, origin (owner p).2 = p.1
  tether : ∀ v z, z ∈ N v → ∀ x, (owner (z, x)).2 ∈ full (owner (v, x)).2
  supply : wire → (Cell a × vertex) × (Cell a × vertex)
  support : ∀ e, (supply e).1.1 = (supply e).2.1 ∧ (supply e).2.2 ∈ core (supply e).1.2
  active : ∀ e t, ∃ q, src q = origin (cond t (supply e).2 (supply e).1).2 ∨
    dst q = origin (cond t (supply e).2 (supply e).1).2
  rule : Spectral.Packet.Rule F (fun i => (owner (src i, ix i), owner (dst i, ix i)))
    (fun _ : Unit => supply)
  cost : Fintype.card wire * u ≤ W * (Fintype.card V * (2 : ℝ) ^ a * B + ∑ v, ∑ x, l v x)
  load : ∀ p, push owner (Function.uncurry l) p + degree supply p * u ≤ 89 * B

attribute [instance] ResetResult.fv ResetResult.fw

/-- Undo the normalization by a single base's capacity. -/
noncomputable def ResetResult.unscale {F : Type} [Field F] {a H D : ℕ} {N : V → Finset V}
    {src dst : U → V} {ix : U → Cell h} {l : V → Cell h → ℝ} {u B W : ℝ} (hb : 0 < B)
    (G : ResetResult F a N src dst ix (fun v x => l v x / B) (u / B) 1 W H D) :
    ResetResult F a N src dst ix l u B W H D := by
  refine { G with cost := ?_, load := ?_ }
  · have hc := G.cost
    simp only [mul_one, ← Finset.sum_div] at hc
    calc
      _ = (Fintype.card G.wire : ℝ) * (u / B) * B := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc hb.le).trans_eq (by field_simp)
  · intro p
    have hc := G.load p
    rw [show Function.uncurry (fun v x => l v x / B) = fun p => Function.uncurry l p / B from rfl,
      push_div, ← mul_div_assoc, ← add_div, mul_one, div_le_iff₀ hb] at hc
    exact hc

end Unification.OmegaNetworks.Compression.Packing
end

/-!
# The reset as an exact wire packet

Good contacts use the fixed reserved links. Exceptional ones have their
own paths in the contact trees. All sites project to a group and a slot
in the common trivalent host.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Schedule

open Finset
open scoped Classical

variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
variable {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ}
variable (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
variable (D : Z.Dispatch o w) (R : Rotor F Y w)

-- Freeze the same finite enumeration as the delivery packet.
instance {P U' X W : Type} [Fintype P] [Fintype X] [Fintype U']
    {leaf : P → X} {point : U' → Bool → P} {good : U' → Prop}
    {edge : U' → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
    {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l' : P → ℝ}
    (p : Delivery leaf point good edge outLeaf cap Y w out l' u) :
    Fintype (p.Wires R) := inferInstance

abbrev Space (V : Type) (h a L : ℕ) := R.Host (Site V (h - a)) L

def terminal (p : V × Cell h) := ((Z.leaf p).drop a, D.terminal p)

def owner (p : V × Cell h) : Cell a × Space R V h a L :=
  (Z.group p.2, R.input (Z.terminal D p))

def mainPlace (x : Site V h × R.Hardware) : Cell a × Space R V h a L :=
  (x.1.group a, Sum.inl (x.1.drop a, x.2))

def treePlace (x : Cell a × Detour.Hub (Site V (h - a) × Fin Y) L) : Cell a × Space R V h a L :=
  (x.1, R.hub x.2)

theorem place_source (q : {i // Z.good i}) (t : Bool) :
    mainPlace R (D.source R q t) = Z.owner (L := L) D R (T.point q.val t) := by
  exact Prod.ext (Z.group_end _ t) rfl

variable (sw : Detour.Switch (Site V (h - a) × Fin Y) L)
variable (ok : ∀ i : U, Z.terminal D (T.point i true) ∈ sw.near (Z.terminal D (T.point i false)))

abbrev Exceptional := {i : U // ¬Z.good i}
abbrev Wires := D.Wires R ⊕ (Fin (Detour.steps L) × Z.Exceptional)

def treeRoute := sw.route (fun i : Z.Exceptional => Z.group (T.ix i.val))
  (fun i t => Z.terminal D (T.point i.val t)) (fun i => ok i.val)

def supply : Z.Wires (L := L) D R → (Cell a × Space R V h a L) × (Cell a × Space R V h a L) :=
  Sum.elim (fun e => Prod.map (mainPlace R) (mainPlace R) (D.supply R e))
    (fun e => Prod.map (treePlace R) (treePlace R) (Z.treeRoute D sw ok e))

def rule :
    Spectral.Packet.Rule F (fun i => (Z.owner D R (T.point i false), Z.owner D R (T.point i true)))
      (fun _ : Unit => Z.supply D R sw ok) := by
  have hf := D.deployRule R
  have hp := hf.place (mainPlace (V := V) (h := h) (a := a) (L := L) R)
  apply Spectral.Packet.Rule.partition Z.good
  · exact hp.congr (by simp only [Z.place_source]) rfl
  · exact (sw.rule (fun i : Z.Exceptional => Z.group (T.ix i.val))
      (fun i t => Z.terminal D (T.point i.val t)) (fun i => ok i.val) F).place (treePlace R)

theorem supported (e : Z.Wires (L := L) D R) :
    let z := Z.supply D R sw ok e
    z.1.1 = z.2.1 ∧ z.2.2 ∈ R.links sw (peer o) z.1.2 := by
  cases e with
  | inl e =>
    refine ⟨D.same_group R (Site.group a) (fun i _ => ?_) e, R.links_net sw _ ?_⟩
    · rw [Z.group_end, Z.group_end]
    · exact D.supply_mem R (Site.drop a) (peer o) (fun q => D.peer_relative q false) e
  | inr e =>
    have ha := sw.route_adj (fun i : Z.Exceptional => Z.group (T.ix i.val))
      (fun i t => Z.terminal D (T.point i.val t)) (fun i => ok i.val) e
    exact ⟨ha.1, R.links_detour sw _ ha.2⟩

end Unification.OmegaNetworks.Compression.Packing.Schedule
end

/-! # Incidence budget on the permutation hardware -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

private theorem add_degree {S A B : Type} [Fintype A] [Fintype B]
    (f : A → S × S) (g : B → S × S) (v : S) :
    degree (Sum.elim f g) v = degree f v + degree g v := by
  rw [degree_sum, degree_sum, degree_sum, Fintype.sum_sum_type]
  rfl

variable {F : Type} [Field F] {Y w n : ℕ} (R : Rotor F Y w)

namespace Rotor

private theorem walk_inj (t : Bool) (i : Fin Y) (j : Fin w) {k l : ℕ}
    (hk : k ≤ Nat.clog 2 w + 1) (hl : l ≤ Nat.clog 2 w + 1)
    (he : R.walk t i j k = R.walk t i j l) : k = l := by
  cases k <;> cases l
  · rfl
  · cases he
  · cases he
  · rename_i k l
    have eq : Tree.climb j k = Tree.climb j l := by simpa [walk] using he
    exact congrArg (fun a => a.val + 1)
      (Tree.climb_injective j (a₁ := ⟨k, by omega⟩) (a₂ := ⟨l, by omega⟩) eq)

private theorem layer_degree (v : R.Hardware) :
    Packing.degree (R.layerEdge (n := n)) v ≤ 3 * n := by
  rw [degree_sum, Fintype.sum_sigma]
  calc
    _ ≤ ∑ _i : Fin n, 3 := by
      apply sum_le_sum
      intro i _
      rcases v with v | v
      · have ht : (∑ e, if R.pos e = v then 1 else 0) ≤ 3 := by
          simpa only [sum_boole, Nat.cast_id, Fintype.card_subtype] using R.degree v
        simp only [Fintype.sum_sum_type] at ht
        simp only [arityCost, layerEdge, edge, Sum.inl.injEq, sum_add_distrib]
        omega
      · simp [arityCost, layerEdge]
    _ = _ := by simp [mul_comm]

variable {A : Type} [Fintype A] (p q : A → Fin Y) (lane : A → Fin n × Fin w)

/-- A path visits each vertex at most once, hence contributes at most
two incidences there. -/
private theorem path_degree (t : Bool) (v : R.Hardware) :
    Packing.degree (R.pathEdge t p lane) v ≤ 2 * Fintype.card A := by
  let : DecidableEq R.Hardware := Classical.typeDecidableEq _
  have once (a : A) (k : ℕ) (hk : k ≤ 1) :
      (∑ j : Fin (Nat.clog 2 w + 1), if R.walk t (p a) (lane a).2 (j.val + k) = v then 1 else 0) ≤ 1 := by
    rw [sum_boole, Nat.cast_id]
    apply card_le_one.mpr
    intro i hi j hj
    have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    exact Fin.ext (Nat.add_right_cancel (R.walk_inj _ _ _ (by omega) (by omega) he))
  rw [degree_sum, Fintype.sum_prod_type, sum_comm]
  calc
    _ ≤ ∑ _a : A, 2 := by
      refine sum_le_sum fun a _ => ?_
      simp only [arityCost, pathEdge, sum_add_distrib]
      exact Nat.add_le_add (once a 0 (by decide)) (once a 1 le_rfl)
    _ = _ := by simp [mul_comm]

theorem supply_degree (v : R.Hardware) :
    Packing.degree (R.supply p q lane) v ≤ 3 * n + 4 * Fintype.card A := by
  rw [supply, add_degree, add_degree]
  have := R.layer_degree (n := n) v
  have := R.path_degree p lane false v
  have := R.path_degree q lane true v
  omega

end Rotor

namespace Delivery

variable {P U X W : Type} [Fintype P] [Fintype U] [Fintype X]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u)

private theorem degree_inside (x : X) (v : R.Hardware) :
    degree (d.inside R) (x, v) = degree (R.supply (d.inputAt x) (d.outputAt x) (d.lane x)) v := by
  let : DecidableEq R.Hardware := Classical.typeDecidableEq _
  rw [degree_sum, degree_sum, Fintype.sum_sigma, sum_eq_single x]
  · simp only [inside, arityCost, Prod.mk.injEq, true_and]
    exact sum_congr rfl (fun _ _ => by congr 1)
  · intro y _ hy
    simp [inside, arityCost, hy]
  · simp

omit [Fintype X] in
private theorem degree_links (x : X) (v : R.Hardware) :
    degree (fun q => (d.target R q false, d.target R q true)) (x, v) ≤
      Fintype.card (GoodEnd leaf point good x) := by
  let : DecidableEq (X × R.Hardware) := Classical.typeDecidableEq _
  have hb : (∑ q : {i // good i}, ∑ t : Bool, if leaf (point q.val t) = x then 1 else 0) =
      Fintype.card (GoodEnd leaf point good x) := by
    rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  have h (q : {i // good i}) (t : Bool) :
      (if d.target R q t = (x, v) then 1 else 0) ≤ if leaf (point q.val t) = x then 1 else 0 := by
    by_cases ht : d.target R q t = (x, v)
    · have he : leaf (point q.val t) = x := congrArg Prod.fst ht
      simp [he, ht]
    · simp [ht]
  rw [degree_sum, ← hb]
  apply sum_le_sum
  intro q _
  rw [Fintype.sum_bool, add_comm]
  unfold arityCost
  exact Nat.add_le_add (h q false) (h q true)

/-- Bound both endpoints of all supply wires on each absolute host site.
This includes repeated incidences and both ends of a loop. -/
theorem incidence (hY : 0 < Y) (hw : 0 < w) (x : X × R.Hardware) :
    degree (d.supply R) x ≤ 8 * (d.layers x.1 * Y * w) := by
  obtain ⟨x, v⟩ := x
  rw [supply, add_degree, degree_inside]
  have hi := R.supply_degree (d.inputAt x) (d.outputAt x) (d.lane x) v
  have hd := degree_links R d x v
  have he := d.card_ends x
  have hl : d.layers x ≤ d.layers x * Y * w :=
    (Nat.le_mul_of_pos_right _ hY).trans (Nat.le_mul_of_pos_right _ hw)
  change _ ≤ 8 * (d.layers x * Y * w)
  omega

end Delivery
end Unification.OmegaNetworks.Compression.Packing
end

/-! # Per-site bounds on loads and wires in the reset packet -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Schedule

open Finset
open scoped Classical

variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
variable {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ}
variable (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
variable (D : Z.Dispatch o w) (R : Rotor F Y w)

private def dest (p : V × Cell h) := (Z.group p.2, Z.terminal D p)

private theorem leaf_of_dest {p q : V × Cell h} (e : Z.dest D p = Z.dest D q) :
    Z.leaf p = Z.leaf q := by
  apply Site.group_drop (Z.leaf_depth p) (Z.leaf_depth q)
  · rw [Z.leaf_group, Z.leaf_group]
    exact congrArg Prod.fst e
  · exact congrArg (fun z => z.2.1) e

private theorem leaf_bound {X : Type} (f : V × Cell h → X)
    (he : ∀ p q, f p = f q → Z.leaf p = Z.leaf q) (x : X) :
    push f (Function.uncurry l) x ≤ 3 := by
  by_cases h : ∃ p, f p = x
  · obtain ⟨p, rfl⟩ := h
    refine le_trans ?_ ((Z.at_leaf (Z.leaf p)).trans (by norm_num))
    unfold push
    apply sum_le_sum
    intro q _
    by_cases hc : f q = f p
    · rw [ite_eq_left hc, ite_eq_left (he _ _ hc)]
    · rw [ite_eq_right hc]
      split_ifs <;> first | exact (Z.sizes _ _).1 | exact le_rfl
  · push Not at h
    simp [push, h]

theorem owner_load (p : Cell a × Space R V h a L) :
    push (Z.owner D R) (Function.uncurry l) p ≤ 3 := by
  apply Z.leaf_bound
  intro q r he
  apply Z.leaf_of_dest D
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  exact Prod.ext h₁ (R.input_injective h₂)

private theorem core_load (z : Cell a × (Site V (h - a) × Fin Y)) :
    degree (fun i => (Z.dest D (T.point i false), Z.dest D (T.point i true))) z * u ≤ 3 := by
  rw [degree_push (fun i t => Z.dest D (T.point i t))]
  change push (Z.dest D ∘ Function.uncurry T.point) _ _ ≤ _
  rw [← push_comp]
  exact (push_le_push (Z.dest D) (fun p => Z.mass p.1 p.2) z).trans
    (Z.leaf_bound _ (fun _ _ => Z.leaf_of_dest D) z)

private theorem main_degree (hY : 0 < Y) (hw : 0 < w) (z : Cell a × Space R V h a L) :
    degree (fun e => Prod.map (mainPlace R) (mainPlace R) (D.supply R e)) z * u ≤ 80 := by
  apply degree_le_map (D.supply R) (mainPlace R) (fun x => a ≤ x.1.depth) u 80 (by norm_num)
  · intro x
    have cost {i n : ℕ} (hi : i ≤ 8 * (n * Y * w)) (hn : (n : ℝ) * Y * w * u ≤ 10) :
        (i : ℝ) * u ≤ 80 := by
      have hc : (i : ℝ) ≤ 8 * ((n : ℝ) * Y * w) := by exact_mod_cast hi
      linarith only [mul_le_mul_of_nonneg_right hc Z.width.le, hn]
    exact cost (D.incidence R hY hw x) (D.cost x.1)
  · intro x hx
    have hempty : IsEmpty (GoodEnd Z.leaf T.point Z.good x.1) :=
      ⟨fun p => hx (p.property ▸ Z.leaf_depth _)⟩
    simpa only [D.empty x.1 hempty, zero_mul, mul_zero, Nat.le_zero] using D.incidence R hY hw x
  · intro x hx y hy he
    obtain ⟨hg, he'⟩ := Prod.mk.inj he
    obtain ⟨hd, hr⟩ := Prod.mk.inj (Sum.inl.inj he')
    exact Prod.ext (Site.group_drop hx hy hg hd) hr

variable (sw : Detour.Switch (Site V (h - a) × Fin Y) L)
variable (ok : ∀ i : U, Z.terminal D (T.point i true) ∈ sw.near (Z.terminal D (T.point i false)))

private theorem tree_degree (z : Cell a × Space R V h a L) :
    degree (fun e => Prod.map (treePlace R) (treePlace R) (Z.treeRoute D sw ok e)) z * u ≤ 6 := by
  apply degree_le_map _ _ (fun _ => True) _ _ (by norm_num)
  · intro p
    let v := (p.1, Detour.owner p.2)
    let f i := (Z.dest D (T.point i false), Z.dest D (T.point i true))
    let e : Z.Exceptional ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
    have ht : degree (Z.treeRoute D sw ok) p ≤ 2 * degree (f ∘ e) v :=
      sw.route_degree (fun i : Z.Exceptional => Z.group (T.ix i.val))
        (fun i t => Z.terminal D (T.point i.val t)) (fun i => ok i.val) p
    have hi : (degree (Z.treeRoute D sw ok) p : ℝ) ≤ 2 * degree f v := by
      exact_mod_cast ht.trans (Nat.mul_le_mul_left 2 (degree_select f e v))
    have hc : degree f v * u ≤ 3 := Z.core_load D v
    linarith only [mul_le_mul_of_nonneg_right hi Z.width.le, hc]
  · simp
  · intro x _ y _ he
    obtain ⟨hg, hx⟩ := Prod.mk.inj he
    exact Prod.ext hg (R.hub_injective hx)

theorem incidence (hY : 0 < Y) (hw : 0 < w) (p : Cell a × Space R V h a L) :
    degree (Z.supply D R sw ok) p * u ≤ 86 := by
  rw [supply, degree_partition, Nat.cast_add, add_mul]
  linarith only [Z.main_degree D R hY hw p, Z.tree_degree D R sw ok p]

def origin : Space R V h a L → V :=
  Sum.elim (fun z => z.1.1) (fun z => z.1.1.1)

/-- No core wiring is introduced at a frozen host position. -/
theorem active (e : Z.Wires (L := L) D R) (t : Bool) :
    ∃ q b, (T.point q b).1 =
      origin R (cond t (Z.supply D R sw ok e).2 (Z.supply D R sw ok e).1).2 := by
  rcases e with (⟨x, e⟩ | q) | ⟨i, q⟩
  · have hn : Nonempty (GoodEnd Z.leaf T.point Z.good x) := by
      rcases e with e | e | e
      · exact ⟨e.2⟩
      · by_contra h
        have he := D.empty x (not_nonempty_iff.mp h)
        have := e.1.isLt
        omega
      · exact ⟨e.2⟩
    obtain ⟨p⟩ := hn
    have hp := congrArg Prod.fst p.property
    refine ⟨p.val.1.val, p.val.2, ?_⟩
    cases t <;> exact hp
  · exact ⟨q.val, t, by cases t <;> rfl⟩
  · have hub (s : Detour.Hub (Site V (h - a) × Fin Y) L) :
        origin R (R.hub s) = (Detour.owner s).1.1 := by cases s <;> rfl
    have path (n : ℕ) :
        ∃ b, (T.point q.val b).1 = origin R (R.hub (sw.path (ok q.val) n)) := by
      rw [hub, sw.path_owner]
      split_ifs
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    refine ⟨q.val, ?_⟩
    cases t
    · exact path i.val
    · exact path (i.val + 1)

end Unification.OmegaNetworks.Compression.Packing.Schedule
end

/-! # Total core width after the degree reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Schedule

open Finset
open scoped Classical

variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
variable {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ}
variable (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
variable (D : Z.Dispatch o w) (R : Rotor F Y w)

/-- Width is measured relative to the capacity of one base. -/
theorem total_cost (c : ℝ) (hc : 0 ≤ c) (hR : (Fintype.card R.E : ℝ) ≤ c * Y * w)
    (he : Detour.steps L * ε ≤ 1) :
    (Fintype.card (Z.Wires (L := L) D R) : ℝ) * u ≤
      (40 * (c + 2 * (Nat.clog 2 w + 1) + 1) + 1) *
        (Fintype.card V * (2 : ℝ) ^ a + ∑ v, ∑ x, l v x) := by
  let A := (univ : Finset (Σ v, Cell (Z.base v))).image (baseSite Z.base Z.depth)
  have act i (hi : Z.good i) t : Z.leaf (T.point i t) ∈ A := by
    rw [Z.routes i hi t]
    exact mem_image_of_mem _ (mem_univ _)
  let M := ∑ v, ∑ x, l v x
  have hM : 0 ≤ M := sum_nonneg fun v _ => sum_nonneg fun x _ => (Z.sizes v x).1
  let X := Fintype.card V * (2 : ℝ) ^ a
  have hX : 0 ≤ X := by unfold X; positivity
  have count : (A.card : ℝ) ≤ 4 * (X + M) := calc
    _ ≤ (Fintype.card (Σ v, Cell (Z.base v)) : ℝ) := Nat.cast_le.mpr card_image_le
    _ ≤ 2 * X + 4 * M := by
      simp only [Fintype.card_sigma, card_cell, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
      simpa only [X, M, mul_assoc] using Z.count
    _ ≤ _ := by linarith
  let C : ℝ := c + 2 * (Nat.clog 2 w + 1) + 1
  have hC : 0 ≤ C := by unfold C; positivity
  have hr : (Fintype.card (D.Wires R) : ℝ) * u ≤ 40 * C * (X + M) := calc
    _ ≤ 10 * C * A.card := D.width_le R c hc Z.width.le hR A act
    _ ≤ 10 * C * (4 * (X + M)) := mul_le_mul_of_nonneg_left count (by positivity)
    _ = _ := by ring
  have ex : (Fintype.card Z.Exceptional : ℝ) * u ≤ ε * M := by
    have hy := Z.exceptional
    unfold Exceptional
    rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const, sum_filter]
    simpa only [ite_not] using hy
  have hd : (Detour.steps L : ℝ) * (Fintype.card Z.Exceptional : ℝ) * u ≤ X + M := calc
    _ ≤ (Detour.steps L : ℝ) * (ε * M) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ex (by positivity)
    _ ≤ M := by rw [← mul_assoc]; exact mul_le_of_le_one_left hM he
    _ ≤ X + M := le_add_of_nonneg_left hX
  change _ ≤ (40 * C + 1) * (X + M)
  unfold Wires
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, add_mul]
  linarith

end Unification.OmegaNetworks.Compression.Packing.Schedule
end

/-!
# Resetting the core degree

The rotor and the core degree determine the depth, load and position
overheads. The full degree, which counts tethers, enters only the bound
on the new full degree. Every core demand is transmitted exactly.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

variable {F V U : Type} [Field F] [Fintype V] [Fintype U] {Y w Δ D h a k : ℕ}

def resetWidth (c : ℝ) (w : ℕ) := 40 * (c + 2 * (Nat.clog 2 w + 1) + 1) + 1

def resetPositions (R : Rotor F Y w) (Δ : ℕ) :=
  2 * (Fintype.card R.Hardware + Y * Fintype.card (Tree.Node (terminalWidth Δ Y)))

abbrev Schedule.Address (h : ℕ) := Σ i : Fin (h + 1), Cell i.val

def Schedule.splitHost (R : Rotor F Y w) (a h L : ℕ) :
    Schedule.Space R V h a L ≃ V × R.Host (Schedule.Address (h - a)) L where
  toFun
    | .inl ((v, j), z) => (v, .inl (j, z))
    | .inr (((v, j), t), r) => (v, .inr ((j, t), r))
  invFun
    | (v, .inl (j, z)) => .inl ((v, j), z)
    | (v, .inr ((j, t), r)) => .inr (((v, j), t), r)
  left_inv := by rintro (x|y) <;> rfl
  right_inv := by rintro ⟨v, x|y⟩ <;> rfl

private theorem size_limit (R : Rotor F Y w) :
    Fintype.card (Schedule.Space R V h a (terminalWidth Δ Y)) ≤
      resetPositions R Δ * 2 ^ (h - a) * Fintype.card V := by
  unfold Schedule.Space Rotor.Host
  unfold resetPositions
  calc
    _ = Fintype.card (Site V (h - a)) *
        (Fintype.card R.Hardware + Y * Fintype.card (Tree.Node (terminalWidth Δ Y))) := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    _ ≤ (2 * 2 ^ (h - a) * Fintype.card V) *
        (Fintype.card R.Hardware + Y * Fintype.card (Tree.Node (terminalWidth Δ Y))) :=
      Nat.mul_le_mul_right _ (Site.card _ _)
    _ = _ := by ring

def Schedule.result {N C : V → Finset V} {src dst : U → V} {ix : U → Cell h}
    {edge : ∀ i, dst i ∈ C (src i)} {l : V → Cell h → ℝ} {u g ε : ℝ}
    (Z : Schedule (coreDemands ix edge) N (resetDelay C Δ D) a k l u g ε)
    {o : Z.Plugs Y} (q : Z.Dispatch o w) (R : Rotor F Y w) (hY : 0 < Y) (hw : 0 < w)
    (hΔ : 0 < Δ) (hD : Δ ≤ D)
    (ns : ∀ v z, z ∈ N v → v ∈ N z) (cs : ∀ v z, z ∈ C v → v ∈ C z)
    (sub : ∀ v, C v ⊆ N v) (ndeg : ∀ v, (N v).card ≤ D)
    (pin : ∀ x : Site V (h - a) × Fin Y, ↥(terminalNear C Δ Y x) ↪ Fin (terminalWidth Δ Y))
    (c : ℝ) (hc : 0 ≤ c) (hR : (Fintype.card R.E : ℝ) ≤ c * Y * w)
    (he : Detour.steps (terminalWidth Δ Y) * ε ≤ 1) :
    ResetResult F a N src dst ix l u 1 (resetWidth c w)
      (resetPositions R Δ) (3 + terminalWidth D Y) := by
  let L := terminalWidth Δ Y
  let sw : Detour.Switch (Site V (h - a) × Fin Y) L :=
    ⟨terminalNear C Δ Y, terminal_symm cs _ _, pin⟩
  have ok (i : U) : Z.terminal q (dst i, ix i) ∈ sw.near (Z.terminal q (src i, ix i)) :=
    mem_product.mpr ⟨Z.leaf_near cs sub (fun _ _ he => by simp [he]) (edge i) (ix i), mem_univ _⟩
  let A := terminalNear (h := h - a) N D Y
  refine {
    vertex := Schedule.Space R V h a L
    wire := Z.Wires (L := L) q R
    core := R.links sw (peer o)
    full := R.full sw (peer o) A
    core_symm := R.links_symm sw _ (peer_involutive o)
    full_symm := R.full_symm sw _ _ (peer_involutive o) (terminal_symm ns _ _)
    sub := R.links_sub sw _ _
    core_degree := R.links_degree sw _
    full_degree := R.full_degree sw _ _ (terminal_card _ _ _ (hΔ.trans_le hD) ndeg)
    positions := size_limit R
    le := (Nat.le_add_right _ _).trans Z.block
    mix := Z.π
    owner := Z.owner q R
    origin := Schedule.origin R
    uniform := ⟨_, inferInstance, Schedule.splitHost R a h L, by rintro (x|y) <;> rfl⟩
    group := fun _ => rfl
    origin_owner := fun _ => rfl
    tether := ?_
    supply := Z.supply q R sw ok
    support := Z.supported q R sw ok
    active := ?_
    rule := Z.rule q R sw ok
    cost := ?_
    load := ?_ }
  · intro v z hz x
    apply R.input_full
    exact mem_product.mpr ⟨Z.leaf_near ns (fun _ => subset_rfl)
      (fun _ _ _ => by split_ifs <;> omega) hz x, mem_univ _⟩
  · intro e t
    obtain ⟨i, b, hb⟩ := Z.active q R sw ok e t
    cases b
    · exact ⟨i, .inl hb⟩
    · exact ⟨i, .inr hb⟩
  · rw [mul_one]
    exact Z.total_cost q R c hc hR he
  · intro p
    have lo := Z.owner_load q R p
    have hi := Z.incidence q R sw ok hY hw p
    linarith

/-- A trivalent rotor of width `w` resets arbitrarily many independent
graphs on a common host. The cutoff for the group length is independent
of the number of frozen neighbors. -/
theorem reset_exists (hY : 0 < Y) (hw : 0 < w)
    (hΔ : 0 < Δ) (enough : 4 * coreBins Δ ≤ Y)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ k, Y ^ 2 * w ≤ 2 ^ k ∧
    ∀ (F : Type) [Field F] (R : Rotor F Y w), (Fintype.card R.E : ℝ) ≤ c * Y * w →
    ∀ (V U : Type) [Fintype V] [Fintype U] (h a D : ℕ), a + k ≤ h → Δ ≤ D →
    ∀ (N C : V → Finset V) (src dst : U → V) (ix : U → Cell h) (edge : ∀ i, dst i ∈ C (src i)),
    (∀ v z, z ∈ N v → v ∈ N z) → (∀ v z, z ∈ C v → v ∈ C z) →
    (∀ v, C v ⊆ N v) → (∀ v, (N v).card ≤ D) → (∀ v, (C v).card ≤ Δ) →
    ∀ (l : V → Cell h → ℝ) (u B : ℝ), (∀ v x, 0 ≤ l v x ∧ l v x ≤ B) →
    0 < u → u ≤ B → (∀ v x, (coreDemands ix edge).incident u v x ≤ l v x) →
    Nonempty (ResetResult F a N src dst ix l u ((2 : ℝ) ^ k * B) (resetWidth c w)
      (resetPositions R Δ) (3 + terminalWidth D Y)) := by
  let L := Detour.steps (terminalWidth Δ Y)
  have hL : 0 < (L : ℝ) := by unfold L Detour.steps; positivity
  obtain ⟨k, hk, ex⟩ := core_schedule Y w Δ (1 / L) hY hw hΔ (by positivity) enough
  refine ⟨k, hk, ?_⟩
  intro F _ R hR V U _ _ h a D ha hD N C src dst ix edge ns cs sub ndeg cdeg l u B hl hu ub mass
  let S := (2 : ℝ) ^ k * B
  have hB : 0 < B := hu.trans_le ub
  have hS : 0 < S := by unfold S; positivity
  have hs : B / S = 1 / (2 : ℝ) ^ k := by unfold S; field_simp
  have hl' v x : 0 ≤ l v x / S ∧ l v x / S ≤ 1 / (2 : ℝ) ^ k :=
    ⟨div_nonneg (hl v x).1 hS.le, (div_le_div_of_nonneg_right (hl v x).2 hS.le).trans_eq hs⟩
  have hi v x : (coreDemands ix edge).incident (u / S) v x ≤ l v x / S := by
    unfold Demands.incident
    rw [push_div]
    exact div_le_div_of_nonneg_right (mass v x) hS.le
  obtain ⟨Z, o, ⟨q⟩⟩ := ex V U h a D ha hD N C src dst ix edge ns cs sub ndeg cdeg
    _ _ hl' (div_pos hu hS) ((div_le_div_of_nonneg_right ub hS.le).trans_eq hs) hi
  have he : (L : ℝ) * (1 / L) ≤ 1 := by simp [hL.ne']
  let sw := Detour.switch (terminalNear (h := h - a) C Δ Y)
    (terminal_symm cs _ _) (terminal_card _ _ _ hΔ cdeg)
  let Q := Z.result q R hY hw hΔ hD ns cs sub ndeg sw.pin c hc hR he
  exact ⟨Q.unscale hS⟩

end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Applying a reset to a core diagram

All exterior ports, including tether ends, remain separately named.
Only crossing supplies survive, still bundled in the original unit.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.ResetResult

open Finset Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {x y : Wire} {a h u D H : ℕ}
  {src dst : E → V} {ix : E → Cell h} {N : V → Finset V} {l : V → Cell h → ℝ} {B W : ℝ}
  (q : ResetResult F a N src dst ix l u B W H D)
  {G : Diagram F x y} (s : Bundles G src dst ix u)

def assign (_ : Unit) (v : G.V) := q.owner (s.place v)

private abbrev raw := (q.rule.bundle u).reindex s.bits

private def demand (e : G.E) :=
  (q.owner (src (s.bits e).1, ix (s.bits e).1), q.owner (dst (s.bits e).1, ix (s.bits e).1))

private theorem aligned : G.Aligned (q.assign s) (fun _ => id) (q.demand s) := by
  intro _ e
  exact ⟨congrArg q.owner (s.left e), congrArg q.owner (s.right e)⟩

abbrev contract := G.replaced (q.raw s) (q.assign s) (fun _ => id) ()

theorem eval_contract (p : Val x) (r : Val y) : (q.contract s).eval p r = G.eval p r := by
  simpa only [Fintype.sum_unique] using G.eval_replaced (q.raw s) (q.assign s) (fun _ => id) p r

abbrev Survivors := {e : q.wire // (q.supply e).1 ≠ (q.supply e).2}

private def crossingIndex :
    q.Survivors × Fin u ≃
      Diagram.Cut (W := fun _ : Unit => fun z : q.wire × Fin u => q.supply z.1) (fun _ => id) () where
  toFun e := ⟨(e.1.val, e.2), e.1.property⟩
  invFun e := (⟨e.val.1, e.property⟩, e.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

def remaining : q.Survivors × Fin u ≃ (q.contract s).E :=
  q.crossingIndex.trans (G.cutEdges (q.raw s) (q.assign s) (fun _ => id) (q.aligned s) ())

def bundles : Bundles (q.contract s) (fun e : q.Survivors => (q.supply e.val).1.2)
    (fun e => (q.supply e.val).2.2) (fun e => (q.supply e.val).1.1) u where
  place := Prod.swap
  bits := (q.remaining s).symm
  left e := by
    obtain ⟨p, rfl⟩ := (q.remaining s).surjective e
    rw [Equiv.symm_apply_apply]
    rfl
  right e := by
    obtain ⟨p, rfl⟩ := (q.remaining s).surjective e
    rw [Equiv.symm_apply_apply, (q.support _).1]
    rfl

theorem cost_contract :
    (Fintype.card (q.contract s).E : ℝ) ≤ W * (Fintype.card V * (2 : ℝ) ^ a * B + ∑ v, ∑ x, l v x) := by
  rw [← Fintype.card_congr (q.remaining s), Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le _))
    (Nat.cast_nonneg _)).trans q.cost

theorem arity_contract (he : ∀ p, (exterior G s.place p : ℝ) ≤ l p.1 p.2)
    (p : Cell a × q.vertex) : ((q.contract s).arity p : ℝ) ≤ 89 * B := by
  have hb := G.arity_replaced (q.raw s) (q.assign s) (fun _ => id) (q.aligned s) () p
  change (q.contract s).arity p ≤ exterior G (q.owner ∘ s.place) p +
    degree (fun i : q.wire × Fin u => q.supply i.1) p at hb
  rw [degree_bundle] at hb
  refine (Nat.cast_le.mpr hb).trans (le_trans ?_ (q.load p))
  rw [Nat.cast_add, Nat.cast_mul, exterior_comp]
  exact add_le_add_left (push_le_push q.owner he p) _

end Unification.OmegaNetworks.Compression.Packing.ResetResult
end

/-! # Degree reset on a common host with frozen tensors -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.HostNet

open Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {h u a : ℕ}
  {L : Fringe x y T} (G : HostNet F L h u)

section Transform
variable {B W : ℝ} {H D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B W H D)

private theorem moved (p : slots x ⊕ slots y) :
    (q.bundles G.units).place (portEnd (q.contract G.units) p) =
      (q.owner (G.units.place (portEnd G.diagram p))).swap := by
  cases p <;> rfl

def afterReset : HostNet F L a u where
  diagram := q.contract G.units
  V := q.vertex
  E := q.Survivors
  src e := (q.supply e.val).1.2
  dst e := (q.supply e.val).2.2
  ix e := (q.supply e.val).1.1
  units := q.bundles G.units
  past := G.carried (Prod.swap ∘ q.owner)
  park := Prod.swap ∘ q.owner ∘ G.park
  frozen := G.frozen ∘ q.origin
  N := q.full
  C := q.core
  ns := q.full_symm
  cs := q.core_symm
  sub := q.sub
  kept t := by
    dsimp only [Function.comp_apply, Prod.fst_swap]
    rw [q.origin_owner]
    exact G.kept t
  core e := by
    have hs t : ¬ G.frozen (q.origin (cond t (q.supply e.val).2 (q.supply e.val).1).2) := by
      obtain ⟨i, he|he⟩ := q.active e.val t
      · exact he ▸ (G.core i).1
      · exact he ▸ (G.core i).2
    exact ⟨hs false, hs true⟩
  edge e := (q.support e.val).2
  tether t := by
    rw [G.moved q t]
    let p := G.units.place (portEnd G.diagram t)
    let z := G.park (L.tensor t)
    change ¬G.frozen (q.origin (q.owner p).2) ∧ (q.owner p).1 = (q.owner z).1 ∧
      (q.owner z).2 ∈ q.full (q.owner p).2
    obtain ⟨hf, hi, he⟩ := G.tether t
    change p.2 = z.2 at hi
    rw [q.origin_owner, q.group, q.group, hi]
    refine ⟨hf, rfl, ?_⟩
    have ht := q.tether p.1 z.1 he p.2
    rw [show (z.1, p.2) = z by rw [hi]] at ht
    exact ht

theorem reset_load (v : q.vertex) (i : Cell a) :
    (G.afterReset q).load v i ≤ 89 * B := by
  let Q := G.afterReset q
  let f := Prod.swap ∘ q.owner
  have hm := G.reassign Q f rfl (G.moved q) rfl (v, i)
  have hp : push f (Function.uncurry G.load) (v, i) = push q.owner (Function.uncurry G.load) (i, v) := by
    apply sum_congr rfl
    intro j _
    simp [f, Prod.ext_iff, and_comm]
  have hd : degree Q.pair (v, i) ≤ degree q.supply (i, v) := by
    let e : Q.E ↪ q.wire := Function.Embedding.subtype _
    refine le_trans ?_ (degree_select q.supply e (i, v))
    rw [degree_sum, degree_sum]
    apply sum_le_sum
    intro t _
    have he := (q.support (e t)).1
    change arityCost (v, i)
      (((q.supply (e t)).1.2, (q.supply (e t)).1.1),
       ((q.supply (e t)).2.2, (q.supply (e t)).1.1)) ≤ arityCost (i, v) (q.supply (e t))
    simp [arityCost, Prod.ext_iff, and_comm, he]
  exact hm.trans ((add_le_add hp.le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
    (Nat.cast_nonneg _))).trans (q.load (i, v)))

theorem afterReset_spec {σ : ℝ} (width : 0 ≤ W)
    (slack : B * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ) :
    (G.afterReset q).Bounded 3 D (89 * B) ∧ (G.afterReset q).X ≤ W * (σ + 2 * G.X + 2 * L.Z) ∧
      G.Preserves (G.afterReset q) ∧ (G.afterReset q).mass = G.mass + 2 * G.X ∧
      G.Tracks (G.afterReset q) (H + 1) := by
  obtain ⟨S, _, β, hβ⟩ := q.uniform
  refine ⟨⟨q.core_degree, q.full_degree, G.reset_load q⟩, ?_,
    ⟨Prod.swap ∘ q.owner, rfl, G.moved q, ⟨(prefixMap q.le).comp q.mix.toLinearMap,
      (prefixMap_onto q.le).comp q.mix.surjective, q.group⟩,
      S, inferInstance, β, fun t => (hβ _).trans (q.origin_owner (G.park t))⟩, G.carry_sum (Prod.swap ∘ q.owner), ?_⟩
  · have hs : (Fintype.card G.V : ℝ) * 2 ^ a * B ≤ σ := by
      rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] at slack
    change ((Fintype.card q.Survivors * u : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le _))
      (Nat.cast_nonneg _)).trans (q.cost.trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith only [hs, G.sum_load]) width

  · have hpos : 0 < H + 1 := by omega
    have ht : G.Tracks (G.afterReset q) (1 * (H + 1)) := by
      refine tracks_of_slots β (fun v => {v}) (by simp [eq_comm]) (by simp) hpos
        (q.positions.trans (by gcongr; omega)) ?_
      intro j
      rw [mem_singleton]
      exact (hβ _).trans ((congrArg (fun p => q.origin p.1) (G.moved q j)).trans
        (q.origin_owner _))
    simpa only [one_mul] using ht

end Transform

/-- Reset all groups using one choice of common links and a single rotor. -/
theorem reset {Y w Δ : ℕ} (hY : 0 < Y) (hw : 0 < w)
    (hΔ : 0 < Δ) (enough : 4 * coreBins Δ ≤ Y)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ k, ∀ (F : Type) [Field F] (R : Rotor F Y w), (Fintype.card R.E : ℝ) ≤ c * Y * w →
      ∀ (T : Type) [Fintype T] (x y : Wire) (L : Fringe x y T)
      (h a u D : ℕ) (B σ : ℝ) (G : HostNet F L h u),
      a + k ≤ h → Δ ≤ D → G.Bounded Δ D B → 0 < u → u ≤ B →
      (2 : ℝ) ^ k * B * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ →
      ∃ Q : HostNet F L a u,
        (∀ x y, Q.diagram.eval x y = G.diagram.eval x y) ∧
        Fintype.card Q.V ≤ resetPositions R Δ * 2 ^ (h - a) * Fintype.card G.V ∧
        Q.Bounded 3 (3 + terminalWidth D Y) (89 * (2 : ℝ) ^ k * B) ∧
        Q.X ≤ resetWidth c w * (σ + 2 * G.X + 2 * L.Z) ∧ G.Preserves Q ∧
        Q.mass = G.mass + 2 * G.X ∧ G.Tracks Q (resetPositions R Δ + 1) := by
  obtain ⟨k, _, ex⟩ := reset_exists hY hw hΔ enough c hc
  refine ⟨k, ?_⟩
  intro F _ R hR T _ x y L h a u D B σ G ha hD bounds hu hb slack
  have load v i : (coreDemands G.ix G.edge).incident u v i ≤ G.load v i := by
    unfold Demands.incident
    rw [← degree_push]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load v i)
  obtain ⟨q⟩ := ex F R hR G.V G.E h a D ha hD G.N G.C G.src G.dst G.ix G.edge G.ns G.cs G.sub
    bounds.2.1 bounds.1 _ _ _ (fun v i => ⟨G.load_nonneg v i, bounds.2.2 v i⟩)
    (Nat.cast_pos.mpr hu) hb load
  obtain ⟨bound, rest⟩ := G.afterReset_spec q (by unfold resetWidth; positivity) slack
  exact ⟨G.afterReset q, q.eval_contract _, q.positions, by simpa only [mul_assoc] using bound, rest⟩

end Unification.OmegaNetworks.Compression.Packing.HostNet
end
