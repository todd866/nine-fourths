-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardPieces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

section
/-!
# Dyadic scales for the many-list descent

The beat count grows like a small fixed multiple of the logarithm of
the tag width. A quadratic exponent in that count is still affordable
for replication, while exponential losses must fit in the width.
-/

namespace Unification.OmegaNetworks.BatchDescent
open Filter

theorem scales (B J : ℕ) (hB : 0 < B) :
    ∀ᶠ w : ℕ in atTop, ∃ j : ℕ, J ≤ j ∧ 1 ≤ j ∧ 2 ^ (B * j) ≤ w ∧ w ≤ 2 ^ (2 * B * j) := by
  filter_upwards [eventually_ge_atTop (2 ^ (B * (J + 1)))] with w hw
  have hw' : 0 < w := (pow_pos (by decide : 0 < 2) _).trans_le hw
  let j := Nat.log 2 w / B
  have low : J + 1 ≤ j := (Nat.le_div_iff_mul_le hB).mpr (by
    rw [mul_comm]
    exact Nat.le_log_of_pow_le (by decide) hw)
  have h₁ : B * j ≤ Nat.log 2 w := Nat.mul_div_le _ _
  have h₂ : Nat.log 2 w < (j + 1) * B := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self j)
  have h₃ : Nat.log 2 w + 1 ≤ 2 * B * j := by nlinarith
  exact ⟨j, by omega, by omega,
    (Nat.pow_le_pow_right (by decide) h₁).trans (Nat.pow_log_le_self 2 hw'.ne'),
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w).le.trans
      (Nat.pow_le_pow_right (by decide) h₃)⟩

private theorem cube_le {j : ℕ} (hj : 16 ≤ j) : j ^ 3 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    calc
      _ ≤ 2 * j ^ 3 := by nlinarith [Nat.mul_le_mul_left (j ^ 2) hj]
      _ ≤ _ := by rw [pow_succ' 2 j]; gcongr

theorem replication {κ : ℝ} (hk : 0 < κ) (v : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ w : ℕ, 2 ^ j ≤ w →
      (2 : ℝ) ^ (v * j ^ 2 : ℕ) ≤ ((2 : ℝ) ^ w : ℝ) ^ κ := by
  obtain ⟨J, hJ⟩ := exists_nat_gt ((v : ℝ) / κ)
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop J] with j hj hj' w hw
  rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : (v : ℝ) ≤ j * κ := (div_le_iff₀ hk).mp (hJ.le.trans (Nat.cast_le.mpr hj'))
  have hpow : (j : ℝ) ^ 3 ≤ w := by exact_mod_cast (cube_le hj).trans hw
  push_cast
  calc
    _ ≤ (j * κ) * (j : ℝ) ^ 2 := by gcongr
    _ = (j : ℝ) ^ 3 * κ := by ring
    _ ≤ _ := by gcongr

theorem saving {B j w : ℕ} (hB : 0 < B) (hw : 1 ≤ w) (hu : w ≤ 2 ^ (2 * B * j)) :
    (1 / 2 : ℝ) ^ j ≤ (w : ℝ) ^ (-(1 / (2 * B : ℝ))) := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hp : (w : ℝ) ^ (1 / (2 * B : ℝ)) ≤ (2 : ℝ) ^ j := calc
    _ ≤ ((2 : ℝ) ^ (2 * B * j : ℕ) : ℝ) ^ (1 / (2 * B : ℝ)) := by gcongr; exact_mod_cast hu
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by norm_num)]
      have : ((2 * B * j : ℕ) : ℝ) * (1 / (2 * B : ℝ)) = j := by push_cast; field_simp
      rw [this, Real.rpow_natCast]
  rw [one_div_pow, Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hp

/-- Round the slot width down to a multiple of the bin size. Keeping
half of the available space suffices for a uniform per-bit bound. -/
theorem fill {q W w : ℕ} (hq : 0 < q) (hW : 0 < W) (hw : 32 * q * W ≤ w) :
    ∃ z, 0 < z ∧ W ∣ z ∧ 16 * q * z ≤ w ∧ w ≤ 32 * q * z := by
  let b := 16 * q * W
  have hb : 0 < b := by unfold b; positivity
  have hbig : 2 * b ≤ w := by unfold b; nlinarith only [hw]
  let l := w / b
  have hl : 2 ≤ l := (Nat.le_div_iff_mul_le hb).mpr hbig
  refine ⟨W * l, by positivity, dvd_mul_right _ _, ?_, ?_⟩
  · rw [← mul_assoc]; exact Nat.mul_div_le w b
  · have ht : w < (l + 1) * b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self l)
    calc
      _ ≤ (l + 1) * b := ht.le
      _ ≤ 2 * l * b := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by unfold b; ring

end Unification.OmegaNetworks.BatchDescent
end

section
/-! # Combining the core and exterior port inventories -/

namespace Unification.OmegaNetworks.BatchDescent.PackRows

variable {H m d e : ℕ} (l : Inventory H m d) (r : Inventory H m e)

def append : Inventory H m (d + e) := fun i j => Fin.append (l i j) (r i j)

@[simp] theorem append_left (i j k) : append l r i j (Fin.castAdd e k) = l i j k := by
  simp [append]

@[simp] theorem append_right (i j k) : append l r i j (Fin.natAdd d k) = r i j k := by
  simp [append]

@[simp] theorem arity_append (i j) : arity (append l r i) j = arity (l i) j + arity (r i) j := by
  simp [arity, Fin.sum_univ_add]

private def lift {d' : ℕ} (l' : Inventory H m d') (f : Fin d ↪ Fin d')
    (hf : ∀ i j k, l' i j (f k) = l i j k) : Endpoints l ↪ Endpoints l' where
  toFun x := ⟨x.1, x.2.1, f x.2.2.1, x.2.2.2.cast (hf _ _ _).symm⟩
  inj' := by
    rintro ⟨i, j, k, b⟩ ⟨i', j', k', b'⟩ he
    have hi : i = i' := congrArg Sigma.fst he
    have hj : j = j' := congrArg (fun x => x.2.1) he
    have hk : k = k' := f.injective (congrArg (fun x => x.2.2.1) he)
    subst i'; subst j'; subst k'
    have hb : b = b' := Fin.ext (congrArg (fun x => x.2.2.2.val) he)
    subst b'
    rfl

private theorem rank_lift {d' : ℕ} (l' : Inventory H m d') (f : Fin d ↪ Fin d')
    (hf : ∀ i j k, l' i j (f k) = l i j k) (x : Endpoints l) :
    rank l' (lift l l' f hf x) = rank l x := by
  have he : port (l' x.1) (f x.2.2.1) = port (l x.1) x.2.2.1 :=
    funext fun k => hf _ k _
  change start (port (l' x.1) (f x.2.2.1)) _ + _ = _
  rw [he]
  rfl

def extendL : Endpoints l ↪ Endpoints (append l r) :=
  lift l _ (Fin.castAddEmb e) (append_left l r)

def extendR : Endpoints r ↪ Endpoints (append l r) :=
  lift r _ (Fin.natAddEmb d) (append_right l r)

@[simp] theorem rank_extendL (x : Endpoints l) : rank (append l r) (extendL l r x) = rank l x :=
  rank_lift ..

@[simp] theorem rank_extendR (x : Endpoints r) : rank (append l r) (extendR l r x) = rank r x :=
  rank_lift ..

theorem channels_disjoint (x : Endpoints l) (y : Endpoints r) :
    (extendL l r x).2.2.1 ≠ (extendR l r y).2.2.1 := by
  intro he
  have hx := x.2.2.1.isLt
  have hh : x.2.2.1.val = d + y.2.2.1.val := congrArg Fin.val he
  omega

noncomputable def combined : Endpoints l ⊕ Endpoints r ≃ Endpoints (append l r) :=
  Equiv.ofBijective (Sum.elim (extendL l r) (extendR l r)) (by
    constructor
    · rintro (x|x) (y|y) he
      · exact congrArg Sum.inl ((extendL l r).injective he)
      · exact (channels_disjoint l r x y (congrArg (fun x => x.2.2.1) he)).elim
      · exact (channels_disjoint l r y x (congrArg (fun x => x.2.2.1) he.symm)).elim
      · exact congrArg Sum.inr ((extendR l r).injective he)
    · rintro ⟨i, j, k, b⟩
      induction k using Fin.addCases with
      | left k => exact ⟨.inl ⟨i, j, k, b.cast (append_left ..)⟩, rfl⟩
      | right k => exact ⟨.inr ⟨i, j, k, b.cast (append_right ..)⟩, rfl⟩)

end Unification.OmegaNetworks.BatchDescent.PackRows
end

section
/-!
# Ordering internal channels

An oriented lane identifies its two hosts and its direction. Within a
lane order bundles by block, breaking ties by an edge key. Hence each
end computes the same ordinal in its own lane, including for loops.
-/

namespace Unification.OmegaNetworks.BatchDescent.PackRows

structure Channels (E : Type) (H m d : ℕ) where
  host : Bool → E → Fin H
  block : E → Fin m
  lane : Bool → E → Fin d
  key : E → ℕ
  lanes : ∀ i j b c, (host b i = host c j ∧ lane b i = lane c j) ↔
    b = c ∧ host false i = host false j ∧ host true i = host true j
  unique : ∀ i j, host false i = host false j → block i = block j → key i = key j → i = j

namespace Channels

open Finset
variable {E : Type} [Fintype E] {H m d : ℕ} (A : Channels E H m d)

def position (x : E × Bool) := (A.host x.2 x.1, A.block x.1, A.lane x.2 x.1)

def pool (p : Fin H × Fin m × Fin d) := univ.filter (fun x => A.position x = p)

def inventory : Inventory H m d := fun a b c => (A.pool (a, b, c)).card

def prior (x : E × Bool) :=
  ((A.pool (A.position x)).filter (fun y => A.key y.1 < A.key x.1)).card

private theorem prior_lt (x : E × Bool) :
    A.prior x < A.inventory (A.host x.2 x.1) (A.block x.1) (A.lane x.2 x.1) := by
  apply card_lt_card
  refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x, ?_, ?_⟩
  · simp [pool]
  · simp

private theorem prior_mono (x y : E × Bool) (he : A.position x = A.position y)
    (hl : A.key x.1 < A.key y.1) : A.prior x < A.prior y := by
  unfold prior
  rw [← he]
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨x, by simp [pool, hl], by simp⟩
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans hl⟩

private def assign (x : E × Bool) : Endpoints A.inventory :=
  ⟨A.host x.2 x.1, A.block x.1, A.lane x.2 x.1, ⟨A.prior x, A.prior_lt x⟩⟩

private theorem assign_injective : Function.Injective A.assign := by
  intro x y h
  have hp : A.position x = A.position y :=
    congrArg (fun p : Endpoints A.inventory => (p.1, p.2.1, p.2.2.1)) h
  have he : A.prior x = A.prior y := congrArg (fun p => p.2.2.2.val) h
  have hk : A.key x.1 = A.key y.1 := by
    rcases lt_trichotomy (A.key x.1) (A.key y.1) with l | l | l
    · exact ((A.prior_mono x y hp l).ne he).elim
    · exact l
    · exact ((A.prior_mono y x hp.symm l).ne he.symm).elim
  obtain ⟨hb, h₁, _⟩ := (A.lanes x.1 y.1 x.2 y.2).mp
    ⟨congrArg Prod.fst hp, congrArg (·.2.2) hp⟩
  exact Prod.ext (A.unique _ _ h₁ (congrArg (·.2.1) hp) hk) hb

private theorem card_endpoints : Fintype.card (E × Bool) = Fintype.card (Endpoints A.inventory) := by
  have he := card_eq_sum_card_fiberwise (s := univ) (f := A.position) (fun i _ => mem_univ _)
  rw [Fintype.sum_prod_type] at he
  simp only [card_univ, Fintype.sum_prod_type] at he
  unfold Endpoints Slots Blocks
  simp_rw [Fintype.card_sigma, Fintype.card_fin]
  exact he

noncomputable def point : E × Bool ≃ Endpoints A.inventory :=
  Equiv.ofBijective A.assign ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨A.assign_injective, A.card_endpoints⟩)

theorem point_val (i : E) (b : Bool) : A.point (i, b) =
    ⟨A.host b i, A.block i, A.lane b i, ⟨A.prior (i, b), A.prior_lt (i, b)⟩⟩ := rfl

def family (i : E) (v : Fin m) : Finset E :=
  univ.filter fun j => A.host false j = A.host false i ∧ A.host true j = A.host true i ∧ A.block j = v

private def flag (b : Bool) : E ↪ E × Bool := ⟨fun i => (i, b), fun _ _ h => congrArg Prod.fst h⟩

private theorem pool_at (i : E) (b : Bool) (v : Fin m) :
    A.pool (A.host b i, v, A.lane b i) = (A.family i v).map (flag b) := by
  ext ⟨j, c⟩
  simp only [pool, position, family, mem_filter, mem_univ, true_and, Prod.mk.injEq, mem_map]
  constructor
  · rintro ⟨hs, hv, hp⟩
    obtain ⟨rfl, he, he'⟩ := (A.lanes _ _ _ _).mp ⟨hs, hp⟩
    exact ⟨j, ⟨he, he', hv⟩, rfl⟩
  · rintro ⟨x, ⟨hs, ht, hv⟩, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨hs', hp⟩ := (A.lanes x i b b).mpr ⟨rfl, hs, ht⟩
    exact ⟨hs', hv, hp⟩

theorem inventory_at (i : E) (b : Bool) (v : Fin m) :
    A.inventory (A.host b i) v (A.lane b i) = (A.family i v).card := by
  rw [inventory, pool_at, card_map]

theorem prior_at (i : E) (b : Bool) :
    A.prior (i, b) = ((A.family i (A.block i)).filter (fun j => A.key j < A.key i)).card := by
  rw [prior, position, pool_at, filter_map, card_map]
  rfl

theorem rank_eq (i : E) (b : Bool) :
    rank A.inventory (A.point (i, b)) = rank A.inventory (A.point (i, false)) := by
  have he : port (A.inventory (A.host b i)) (A.lane b i) =
      port (A.inventory (A.host false i)) (A.lane false i) := by
    funext v
    simp only [port, inventory_at]
  simp only [rank, point_val, he, prior_at]

variable {u v K d' : ℕ} {r : Inventory H m d'} (L : Layout (append A.inventory r) u v K)

noncomputable def loc (i : E) (b : Bool) := L.portSlots (extendL A.inventory r (A.point (i, b)))

theorem col_eq (i : E) (b : Bool) : (A.loc L i b).2 = (A.loc L i (!b)).2 := by
  apply Fin.ext
  unfold loc
  rw [L.ordinal, L.ordinal, rank_extendL, rank_extendL, A.rank_eq i b, A.rank_eq i (!b)]

theorem row_eq (i j : E) (b c : Bool) :
    (A.loc L i b).1 = (A.loc L j c).1 ↔ b = c ∧
      A.host false i = A.host false j ∧ A.host true i = A.host true j ∧
      rank A.inventory (A.point (i, false)) / (2 * u) = rank A.inventory (A.point (j, false)) / (2 * u) := by
  unfold loc
  rw [L.row_eq, rank_extendL, rank_extendL, A.rank_eq i b, A.rank_eq j c]
  change (A.host b i = A.host c j ∧ (Fin.castAddEmb d') (A.lane b i) = (Fin.castAddEmb d') (A.lane c j)) ∧ _ ↔ _
  rw [(Fin.castAddEmb d').injective.eq_iff, A.lanes, and_assoc, and_assoc]

end Channels
end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-! # Internal channel inventories from a posted core diagram -/

noncomputable section
namespace Unification.OmegaNetworks

namespace BatchDescent.PackRows.Channels

variable {E : Type} [Fintype E] {H m d : ℕ} (A : Channels E H m d)

theorem total_eq : ∑ i, total (A.inventory i) = 2 * Fintype.card E := by
  have he := Fintype.card_congr A.point
  unfold Endpoints Slots Blocks at he
  simp_rw [Fintype.card_sigma, Fintype.card_fin] at he
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm] at he
  exact he.symm

theorem arity_eq (i : Fin H) (j : Fin m) :
    arity (A.inventory i) j =
      ∑ e, ((if A.host false e = i ∧ A.block e = j then 1 else 0) +
            (if A.host true e = i ∧ A.block e = j then 1 else 0)) := by
  let s := Finset.univ.filter (fun t : E × Bool => A.host t.2 t.1 = i ∧ A.block t.1 = j)
  have h (k : Fin d) : A.inventory i j k = (s.filter (fun t => A.lane t.2 t.1 = k)).card := by
    simp only [inventory, pool, position, s, Finset.filter_filter, Prod.mk.injEq, and_assoc]
  unfold arity
  simp_rw [h]
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)]
  unfold s
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun e _ => (Fintype.sum_bool _).trans (Nat.add_comm ..)

end BatchDescent.PackRows.Channels

namespace Assembly.Scheme.Posting
open BatchDescent.PackRows Packing Coloring
open scoped Classical

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
    {S : Scheme F} {r : S.format.obj} {G : HostNet F L h z}
    (p : S.Posting r G) (hz : 0 < z)

include hz in
theorem neighbor (i : G.E) (b : Bool) :
    (r (p.host (side G i b))).1 (p.index (side G i b) (side G i (!b))) =
      p.host (side G i (!b)) := by
  cases b
  · exact p.target hz i
  · have he := (p.internal (G.units.bits.symm (i, ⟨0, hz⟩))).1
    change S.peer r (p.toSeating.ends (endBit G i false _)).1 =
      some (p.toSeating.ends (endBit G i true _)).1 at he
    rw [(p.ordered _ _ _).1, (p.ordered _ _ _).1] at he
    have hr := (p.proper _ _ he).1
    rw [peer, p.link] at hr
    exact congrArg (fun j : S.Span => j.1.1) (Option.some.inj hr)

def lane (b : Bool) (i : G.E) : Fin (2 * 2 ^ S.d) :=
  finProdFinEquiv (finTwoEquiv.symm b, p.index (side G i b) (side G i (!b)))

def channels (p : S.Posting r G) (hz : 0 < z) : Channels G.E (2 ^ S.m) (2 ^ S.h) (2 * 2 ^ S.d) where
  host b i := p.host (side G i b)
  block i := p.block (G.ix i)
  lane := p.lane
  key i := (p.stub i false).val
  lanes i j b c := by
    constructor
    · rintro ⟨he, hl⟩
      obtain ⟨hb, ht⟩ := Prod.mk.inj (finProdFinEquiv.injective hl)
      have eq := finTwoEquiv.symm.injective hb
      subst c
      have ho : p.host (side G i (!b)) = p.host (side G j (!b)) := by
        rw [← p.neighbor hz i b, ← p.neighbor hz j b, he, ht]
      cases b
      · exact ⟨rfl, he, ho⟩
      · exact ⟨rfl, ho, he⟩
    · rintro ⟨rfl, hl, hr⟩
      have eq (b) : side G i b = side G j b := by
        cases b
        · exact p.host.injective hl
        · exact p.host.injective hr
      simp only [lane, eq, and_self]
  unique i j hi hb he := by
    apply p.distinct hz
    unfold span spanAt
    rw [hi, hb, Fin.ext he]

theorem channels_arity (i : G.V) (j : Cell h) :
    arity ((p.channels hz).inventory (p.host i)) (p.block j) = degree G.pair (i, j) := by
  rw [Channels.arity_eq, degree_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [channels, side, arityCost, HostNet.pair, Prod.ext_iff]

end Assembly.Scheme.Posting
end Unification.OmegaNetworks
end

/-!
# Recovering the internal channel order from local metadata

The key of a source endpoint is its own stub index. At a destination
it is the peer stub index in the local pattern. Lane sizes and copy
ordinals can thus be computed without looking at other host positions.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring BatchDescent.PackRows Packing
open scoped Classical

namespace Pattern

variable {F : Type} {d k e : ℕ} (p : Pattern F d k e)

/-- The oriented lane and source stub of a positive internal span. -/
def inner (i : B e) : Option (Fin (2 * 2 ^ d) × B e) :=
  if p.width 0 i = 0 then none else
  (p.peer 0 i).map fun a =>
    let t := p.direction 0 i
    (finProdFinEquiv (finTwoEquiv.symm t, a.1), if t then a.2.2 else i)

def innerCount (j : Fin (2 * 2 ^ d)) :=
  (Finset.univ.filter fun i => ∃ a, p.inner i = some (j, a)).card

def innerPrior (j : Fin (2 * 2 ^ d)) (z : B e) :=
  (Finset.univ.filter fun i => ∃ a, p.inner i = some (j, a) ∧ a < z).card

end Pattern

namespace Scheme.Posting

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
    {S : Scheme F} {r : S.format.obj} {G : HostNet F L h z}
    (p : S.Posting r G) (hz : 0 < z)

include hz in
theorem inner_spec (i : G.E) (t : Bool) :
    (S.pattern r (p.span i t).1).inner (p.stub i t) = some (p.lane t i, p.stub i false) := by
  have hw := p.length i t
  have hd := p.dir i t
  have hp := p.link i t
  change (S.pattern r (p.span i t).1).width 0 (p.stub i t) = z at hw
  change (S.pattern r (p.span i t).1).direction 0 (p.stub i t) = t at hd
  change (S.pattern r (p.span i t).1).peer 0 (p.stub i t) = _ at hp
  rw [Pattern.inner, hw, ite_eq_right hz.ne', hp, hd]
  cases t <;> rfl

theorem found (a : S.Span) (hs : 0 < S.width r a) (hv : (S.peer r a).isSome) :
    ∃ i : G.E × Bool, p.span i.1 i.2 = a := by
  obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨a, ⟨0, hs⟩⟩
  have he : (p.toSeating.ends q).1 = a := congrArg Sigma.fst hq
  rcases q with (i|e)|(i|e)
  · rw [← he, p.input] at hv
    cases hv
  · obtain ⟨⟨i, j⟩, rfl⟩ := G.units.bits.symm.surjective e
    exact ⟨(i, false), (p.ordered i false j).1.symm.trans he⟩
  · rw [← he, p.output] at hv
    cases hv
  · obtain ⟨⟨i, j⟩, rfl⟩ := G.units.bits.symm.surjective e
    exact ⟨(i, true), (p.ordered i true j).1.symm.trans he⟩

include hz in
theorem inner_iff (i : B S.m) (j : B S.h) (s : B S.e) (l : Fin (2 * 2 ^ S.d)) (u : B S.e) :
    (S.pattern r (i, j, 0)).inner s = some (l, u) ↔
      ∃ w : G.E × Bool, (p.channels hz).position w = (i, j, l) ∧
        p.stub w.1 w.2 = s ∧ p.stub w.1 false = u := by
  constructor
  · intro he
    let a : S.Span := ((i, j, 0), s)
    have hw : 0 < S.width r a := by
      by_contra! h
      have ha : (S.pattern r (i, j, 0)).width 0 s = 0 := Nat.eq_zero_of_le_zero h
      simp [Pattern.inner, ha] at he
    have hv : (S.peer r a).isSome := by
      cases hl : (S.pattern r (i, j, 0)).peer 0 s with
      | none => simp [Pattern.inner, hl] at he
      | some v => simp [a, peer, hl]
    obtain ⟨⟨w, t⟩, eq⟩ := p.found a hw hv
    have hp := p.inner_spec hz w t
    have hs : p.stub w t = s := congrArg Prod.snd eq
    rw [hs, eq, he] at hp
    obtain ⟨hl, hu⟩ := Prod.mk.inj (Option.some.inj hp.symm)
    exact ⟨(w, t), Prod.ext (congrArg (·.1.1) eq) (Prod.ext (congrArg (·.1.2.1) eq) hl), hs, hu⟩
  · rintro ⟨⟨w, t⟩, hp, rfl, rfl⟩
    change (p.host (side G w t), p.block (G.ix w), p.lane t w) = (i, j, l) at hp
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hp |>.imp_right Prod.mk.inj
    exact p.inner_spec hz w t

private theorem filtered (i : B S.m) (j : B S.h) (l : Fin (2 * 2 ^ S.d)) (P : B S.e → Prop)
    [DecidablePred P] :
    (((p.channels hz).pool (i, j, l)).filter (fun w => P (p.stub w.1 false))).card =
      (Finset.univ.filter fun s => ∃ u, (S.pattern r (i, j, 0)).inner s = some (l, u) ∧ P u).card := by
  let A := p.channels hz
  have get (w : G.E × Bool) (hw : w ∈ A.pool (i, j, l)) :
      (S.pattern r (i, j, 0)).inner (p.stub w.1 w.2) = some (l, p.stub w.1 false) :=
    (p.inner_iff hz _ _ _ _ _).mpr ⟨w, (Finset.mem_filter.mp hw).2, rfl, rfl⟩
  refine Finset.card_bij (fun w _ => p.stub w.1 w.2) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw, hp⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, get w hw, hp⟩
  · intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).1
    have hy' := (Finset.mem_filter.mp hy).1
    have hh := get x hx'
    rw [he, get y hy'] at hh
    have hk : A.key x.1 = A.key y.1 := congrArg Fin.val (Prod.mk.inj (Option.some.inj hh.symm)).2
    have ht := (Finset.mem_filter.mp hx').2.trans (Finset.mem_filter.mp hy').2.symm
    obtain ⟨hb, hl, _⟩ := (A.lanes _ _ _ _).mp ⟨congrArg Prod.fst ht, congrArg (·.2.2) ht⟩
    exact Prod.ext (A.unique _ _ hl (congrArg (·.2.1) ht) hk) hb
  · intro s hs
    obtain ⟨u, hu, hp⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨w, hw, he, hf⟩ := (p.inner_iff hz _ _ _ _ _).mp hu
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, ?_⟩, he⟩
    rwa [hf]

theorem channels_count (i : B S.m) (j : B S.h) (l : Fin (2 * 2 ^ S.d)) :
    (p.channels hz).inventory i j l = (S.pattern r (i, j, 0)).innerCount l := by
  simpa [Channels.inventory, Pattern.innerCount] using p.filtered hz i j l (fun _ => True)

theorem channels_prior (i : G.E) (b : Bool) :
    (p.channels hz).prior (i, b) =
      (S.pattern r (p.span i b).1).innerPrior (p.lane b i) (p.stub i false) :=
  p.filtered hz _ _ _ (fun k => k < p.stub i false)

end Scheme.Posting
end Unification.OmegaNetworks.Assembly
end

/-! # The dictionary product equals the product of occurrence tables -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Pieces
open Assembly Coloring PackRows Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {d u v K p : ℕ}
  {l : Inventory (2 ^ S.m) (2 ^ S.h) d} (B : Pieces S r l v p)

def equiv : units S r (bundleSize v p) ≃ Endpoints l :=
  Equiv.sigmaCongrRight fun i => Equiv.sigmaCongrRight (B.locate i)

def slots : S.Pin r ≃ Endpoints l × Payload v (Fin p) :=
  (join S r _ B.uniform).symm.trans (B.equiv.prodCongr finProdFinEquiv.symm)

def inside (L : PackRows.Layout l u v K) : S.Pin r ↪ Address v K × Row (Fin (2 * v)) (Fin (2 * u)) (Fin p) :=
  B.slots.toEmbedding.trans <| (L.portSlots.prodMap (.refl _)).trans
    (Equiv.prodAssoc _ _ _).toEmbedding

theorem inside_join (L : PackRows.Layout l u v K) (x : units S r (bundleSize v p))
    (t : Fin (bundleSize v p)) :
    B.inside L (join S r _ B.uniform (x, t)) =
      ((L.portSlots (B.equiv x)).1, (L.portSlots (B.equiv x)).2, finProdFinEquiv.symm t) := by
  unfold inside slots
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

def Room := ∀ i j, arity (l i) j ≤ u

include B in
theorem fits (ha : Room (l := l) (u := u)) (i j) :
    Fintype.card (Parts.Unit (pattern S r i j) (bundleSize v p)) ≤ u := by
  rw [Fintype.card_congr (B.locate i j), Fintype.card_sigma]
  simpa only [Fintype.card_fin, arity] using ha i j

def index (ha : Room (l := l) (u := u)) : Index l u :=
  fun i j => (B.locate i j).symm.toEmbedding.trans (Parts.number _ _ (B.fits ha i j))

variable [Field F]

private theorem eval_entry (ha : Room (l := l) (u := u))
    (y : Endpoints l → Payload v (Fin p) → Bool) (i j) :
    entry S u v p (labels S r i j) (padded (B.index ha) y i j) =
      ∏ k : Coloring.B S.k, S.table r (i, j, k) (Function.uncurry y ∘ B.slots ∘ S.port r (i, j, k)) := by
  unfold entry labels
  rw [Equiv.symm_apply_apply]
  unfold entryAt
  dsimp only
  rw [dite_eq_left ⟨B.uniform i j, B.fits ha i j⟩]
  unfold Parts.value
  apply Finset.prod_congr rfl
  intro k _
  unfold Scheme.table
  apply congrArg
  funext s t
  let a := (Parts.join _ _ (B.uniform i j)).symm ⟨(k, s), t⟩
  have he : B.index ha i j (B.locate i j a.1) = Parts.number _ _ (B.fits ha i j) a.1 := by
    simp [index]
  change padded (B.index ha) y i j (Parts.number _ _ (B.fits ha i j) a.1, finProdFinEquiv.symm a.2) =
    y ⟨i, j, B.locate i j a.1⟩ (finProdFinEquiv.symm a.2)
  rw [← he, padded_at]

theorem product (ha : Room (l := l) (u := u)) (L : PackRows.Layout l u v K)
    (y : Address v K × Row (Fin (2 * v)) (Fin (2 * u)) (Fin p) → Bool) :
    (∏ i, ∏ j, entry S u v p (labels S r i j)
      (padded (B.index ha) (fun z t => y ((L.portSlots z).1, (L.portSlots z).2, t)) i j)) =
    ∏ v, S.table r v (y ∘ B.inside L ∘ S.port r v) := by
  simp only [Fintype.prod_prod_type, eval_entry]
  rfl

end Unification.OmegaNetworks.BatchDescent.Pieces
end

/-!
# Padded port slots

Check one row at a time by table lookup. The routing description names
the port sockets actually consumed. Every other socket must be zero
to avoid introducing multiplicities when summing over private wires.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows
open Classical Transcript

variable {H m d u v K : ℕ} {l : Inventory H m d} {P X : Type}

def Layout.Padded (L : Layout l u v K) (x : Address v K × Fin (2 * u) → Payload v P → Bool) : Prop :=
  ∀ i ∉ Set.range L.portSlots, ∀ t, x i t = false

private theorem used (L : Layout l u v K) (r : Address v K) (s : Fin (2 * u)) :
    (∃ j, L.moves r.1 (j, r.2, s) = true) ↔ (r, s) ∈ Set.range L.portSlots := by
  simp only [Layout.moves, decide_eq_true_eq]
  constructor
  · rintro ⟨_, i, _, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨((L.tableSlots i).1.2, (L.tableSlots i).2), i, ?_, hi⟩
    exact Prod.ext (Prod.ext ((L.bin_eq i).trans (congrArg (·.1.1) hi)) rfl) rfl

private abbrev Pins (v u : ℕ) (P : Type) := Route v u ⊕ (Fin (2 * u) × Payload v P)

private def ok (x : Pins v u P → Bool) : Prop :=
  ∀ s, (¬∃ j : Socket v u, x (.inl (j, j.1, s)) = true) → ∀ t, x (.inr (s, t)) = false

variable (F : Type) [Field F] (control : Fin K → Route v u → X ⊕ Bool)
    (port : Fin K → Socket v u → Payload v P → X ⊕ Bool)

private def tap (r : Address v K) : Pins v u P → X ⊕ Bool
  | .inl j => control r.1 (j.1, r.2, j.2.2)
  | .inr t => port r.1 (r.2, t.1) t.2

def zeroTest (x : X → Bool) : F :=
  ∏ r, if ok (Sum.elim x id ∘ tap control port r) then 1 else 0

variable {F}

theorem packed_zero [Fintype P] [Fintype X] {w j a : ℕ}
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (ha : 3 ≤ a) (hb : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ a)
    (hwidth : Fintype.card (Route v u) + Fintype.card (Fin (2 * u) × Payload v P) < j)
    (hrows : Fintype.card (Address v K) ≤ 2 ^ j) :
    WideWeight F a (SortTables F w) (zeroTest F control port) (4 * Fintype.card X + 11000 * 2 ^ j * (1 + j)) :=
  dictionary hj hj' ha hb (by rw [Fintype.card_sum]; exact hwidth) hrows
    (fun x => if ok x then 1 else 0) (tap control port)

variable {control port}

theorem zeroTest_eq (L : Layout l u v K) (x : X → Bool) (hm : ∀ g, Sum.elim x id ∘ control g = L.moves g) :
    zeroTest F control port x = if L.Padded (readPort port x) then 1 else 0 := by
  have eq (r : Address v K) : ok (Sum.elim x id ∘ tap control port r) ↔
      ∀ s, (r, s) ∉ Set.range L.portSlots → ∀ t, readPort port x (r, s) t = false := by
    change (∀ s, (¬∃ j, (Sum.elim x id ∘ control r.1) (j, r.2, s) = true) →
      ∀ t, readPort port x (r, s) t = false) ↔ _
    simp only [hm, used]
  simp only [zeroTest, Finset.prod_boole, Finset.mem_univ, forall_const, eq]
  congr 1
  exact propext ⟨fun h i => h i.1 i.2, fun h r s => h (r, s)⟩

end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-!
# Uniform scale choices for the exact batch descent

The number of terminal blocks and the maximum number of rows in a
bin have independent polynomial bounds in the desired width saving.
Only after fixing these bounds do we choose the fraction of the
address length available for a bundle.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Packing Filter

variable (F : Type) [Field F]

structure Recipe where
  b : ℕ
  n : ℕ
  e : ℕ
  H : ℕ
  C : ℝ
  beats : ∀ j : ℕ, 0 < j → Reduction F 8 3 (b ^ j) (n * j) (e ^ j) (H ^ j) ((1 / 2) ^ j) C

theorem recipe (h : ¬Tagged.Hard F) : Nonempty (Recipe F) := by
  obtain ⟨b, n, e, H, C, _, _, beat⟩ := Packing.beats (.inr h) 8 (by decide)
  exact ⟨⟨b, n, e, H, C, fun j hj => beat j hj F⟩⟩

namespace Recipe
variable {F} (P : Recipe F)

theorem b_pos : 0 < P.b := by simpa using (P.beats 1 Nat.one_pos).unit
theorem H_pos : 0 < P.H := by simpa using (P.beats 1 Nat.one_pos).overhead

def group (j : ℕ) := (P.H + 5) * j
def blocks (R j : ℕ) := R * j + (P.n * j) * P.group j
def batch (R j z : ℕ) := 2 ^ (P.blocks R j) * (P.b ^ j * z)

theorem group_room (j : ℕ) (hj : 1 ≤ j) :
    12 * (P.H ^ j : ℕ) ≤ (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ (P.group j) := by
  have hp : (P.H : ℝ) ≤ (2 : ℝ) ^ P.H := by exact_mod_cast (Nat.lt_two_pow_self (n := P.H)).le
  rw [group, pow_mul, ← mul_pow, pow_add, Nat.cast_pow]
  calc
    _ ≤ (12 : ℝ) ^ j * ((2 : ℝ) ^ P.H) ^ j := by
      gcongr
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) hj
    _ = (12 * (2 : ℝ) ^ P.H) ^ j := (mul_pow _ _ _).symm
    _ ≤ _ := by apply pow_le_pow_left₀ (by positivity); linarith [pow_pos (by norm_num : (0 : ℝ) < 2) P.H]

theorem expand {a b : Wire} (G : Diagram F a b) (hg : G.Trivalent)
    {M j z : ℕ} (hsize : Fintype.card G.V + wd a + wd b ≤ M)
    (hj : 1 ≤ j) (hz : 0 < z) (R : ℕ) :
    let h := P.blocks R j
    let u := P.b ^ j * z
    (Stack.start G h u).Expands (P.H ^ j * (5 * 2 ^ h * M * P.b ^ j)) (fun Q : HostNet F _ (R * j) z =>
      Q.seats ≤ P.H ^ j * (2 * M * 2 ^ h) ∧ Q.Bounded 3 (8 ^ (P.e ^ j)) ((P.H ^ j : ℕ) * (6 * (u : ℝ))) ∧
      Q.X ≤ (P.batch R j z : ℝ) * ((3 + P.C) * (1 / 2 : ℝ) ^ j * M + P.C * (wd a + wd b : ℕ)) ∧
      Q.seats ≤ P.H ^ j * (Stack.start G h u).seats ∧ Q.mass ≤ 10 * (P.H ^ j) * (P.batch R j z) * M ∧
      (∀ p, Q.past p ≤ 6 * u * (P.H ^ j) * 2 ^ (P.group j)) ∧ (Stack.start G h u).Tracks Q (P.H ^ j)) :=
  Stack.reduce (P.beats j hj) (pow_le_one₀ (by norm_num) (by norm_num)) G hg M (P.group j)
    (R * j) z hsize hz rfl le_rfl (P.group_room j hj)

private theorem power_le (b j : ℕ) : b ^ j ≤ 2 ^ (b * j) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := b)).le j

theorem parameters (R Q W B J : ℕ) (hB : 5 + Q + P.b + W ≤ B)
    {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ w : ℕ in atTop, ∃ j z : ℕ, J ≤ j ∧ 1 ≤ j ∧ 2 ^ (B * j) ≤ w ∧ w ≤ 2 ^ (2 * B * j) ∧
      0 < z ∧ 2 ^ (W * j) ∣ z ∧
      16 * (2 ^ (Q * j) * P.b ^ j) * z ≤ w ∧ w ≤ 32 * (2 ^ (Q * j) * P.b ^ j) * z ∧
      0 < P.batch R j z ∧ (P.batch R j z : ℝ) ≤ ((2 : ℝ) ^ w : ℝ) ^ κ := by
  let v := R + 2 * B + P.n * (P.H + 5)
  obtain ⟨j₀, h₀⟩ := eventually_atTop.mp (replication hk v)
  filter_upwards [scales B (max j₀ J) (by omega)] with w hw
  obtain ⟨j, hj, hj', hl, hu⟩ := hw
  have hr : 32 * (2 ^ (Q * j) * P.b ^ j) * 2 ^ (W * j) ≤ w := calc
    _ ≤ 2 ^ 5 * (2 ^ (Q * j) * 2 ^ (P.b * j)) * 2 ^ (W * j) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left _ (power_le P.b j)))
    _ = 2 ^ (5 + (Q * j + P.b * j) + W * j) := by simp only [pow_add]
    _ ≤ 2 ^ (B * j) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ ≤ _ := hl
  have hb := P.b_pos
  obtain ⟨z, hz, hdz, hlo, hup⟩ := fill (by positivity) (by positivity) hr
  have hd : 0 < P.batch R j z := by unfold batch; positivity
  refine ⟨j, z, (le_max_right _ _).trans hj, hj', hl, hu, hz, hdz, hlo, hup, hd, ?_⟩
  have hjw : 2 ^ j ≤ w := (Nat.pow_le_pow_right (by decide) (by nlinarith : j ≤ B * j)).trans hl
  have hwidth : P.b ^ j * z ≤ w := calc
    _ ≤ (16 * 2 ^ (Q * j)) * (P.b ^ j * z) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ _ := by simpa [mul_assoc] using hlo
  have hlayers : P.blocks R j + 2 * B * j ≤ v * j ^ 2 := by
    unfold blocks group v
    nlinarith only [Nat.mul_le_mul_left (R + 2 * B) (show j ≤ j ^ 2 by nlinarith)]
  have hbatch : P.batch R j z ≤ 2 ^ (v * j ^ 2) := calc
    _ ≤ 2 ^ (P.blocks R j) * 2 ^ (2 * B * j) := Nat.mul_le_mul_left _ (hwidth.trans hu)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hlayers
  exact (show (P.batch R j z : ℝ) ≤ (2 : ℝ) ^ (v * j ^ 2) by exact_mod_cast hbatch).trans
    (h₀ j ((le_max_left _ _).trans hj) w hjw)

end Recipe
end Unification.OmegaNetworks.BatchDescent
end

/-!
# Splitting posted diagrams into ordered pieces

A positive internal span is one entire unit. Exterior spans may
contain several units. Their ordering is supplied independently.
-/

noncomputable section
namespace Unification.OmegaNetworks

namespace BatchDescent
open Assembly

variable {F : Type} {S : Scheme F} {r : S.format.obj} {z : ℕ}

def unitSpan (t : units S r z) : S.Span := ((t.1, t.2.1, t.2.2.1.1), t.2.2.1.2)

abbrev outer (S : Scheme F) (r : S.format.obj) (z : ℕ) :=
  {t : units S r z // S.peer r (unitSpan t) = none}

theorem unit_ext {a b : units S r z} (h : unitSpan a = unitSpan b)
    (hk : a.2.2.2.val = b.2.2.2.val) : a = b := by
  obtain ⟨i, j, ⟨k, s⟩, t⟩ := a
  obtain ⟨i', j', ⟨k', s'⟩, t'⟩ := b
  simp only [unitSpan, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
  have he : t = t' := Fin.ext hk
  rw [he]

end BatchDescent

namespace Assembly.Scheme.Posting
open BatchDescent BatchDescent.PackRows Packing Coloring
open scoped Classical

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
    {S : Scheme F} {r : S.format.obj} {G : HostNet F L h z} (p : S.Posting r G) (hz : 0 < z)

def unitOf (i : G.E) (b : Bool) : units S r z :=
  ⟨p.host (side G i b), p.block (G.ix i), (0, p.stub i b), ⟨0, by
    change 0 < S.width r (p.span i b) / z
    rw [p.length, Nat.div_self hz]
    decide⟩⟩

@[simp] theorem unitSpan_unitOf (i : G.E) (b : Bool) :
    unitSpan (p.unitOf hz i b) = p.span i b := rfl

include hz in
theorem span_peer (i : G.E) (b : Bool) :
    S.peer r (p.span i b) = some (p.span i (!b)) := by
  rw [peer, p.link]
  simp only [Option.map_some, span, spanAt, p.neighbor hz]

private theorem unitOf_eq {u : units S r z} (i : G.E) (b : Bool) (hs : unitSpan u = p.span i b) :
    u = p.unitOf hz i b := by
  refine unit_ext hs ?_
  have hl : u.2.2.2.val < S.width r (unitSpan u) / z := u.2.2.2.isLt
  rw [hs, p.length, Nat.div_self hz] at hl
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)

theorem unit_cases (u : units S r z) :
    S.peer r (unitSpan u) = none ∨ ∃ i b, u = p.unitOf hz i b := by
  cases hs : S.peer r (unitSpan u) with
  | none => exact .inl rfl
  | some t =>
    have hl : 0 < S.width r (unitSpan u) :=
      (show 0 < S.width r (unitSpan u) / z from u.2.2.2.pos).trans_le (Nat.div_le_self _ _)
    obtain ⟨⟨i, b⟩, he⟩ := p.found _ hl (by simp [hs])
    exact .inr ⟨i, b, p.unitOf_eq hz i b he.symm⟩

theorem joined (uniform : ∀ i j, Parts.Uniform (BatchDescent.pattern S r i j) z)
    {s t : units S r z} {i j : Fin z}
    (he : S.Joins r (BatchDescent.join S r z uniform (s, i)) (BatchDescent.join S r z uniform (t, j))) :
    i = j ∧ ∃ e b, s = p.unitOf hz e b ∧ t = p.unitOf hz e (!b) := by
  have hs : S.peer r (unitSpan s) = some (unitSpan t) := he.1
  rcases p.unit_cases hz s with hn | ⟨e, b, rfl⟩
  · rw [hn] at hs; cases hs
  rw [unitSpan_unitOf, p.span_peer hz] at hs
  have ht := p.unitOf_eq hz e (!b) (Option.some.inj hs).symm
  subst t
  exact ⟨Fin.ext he.2, e, b, rfl, rfl⟩

private theorem unitOf_inj : Function.Injective (Function.uncurry (p.unitOf hz)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ hh
  have he : p.span i b = p.span j c := congrArg unitSpan hh
  have ho := congrArg (S.direction r) he
  rw [p.dir, p.dir] at ho
  subst c
  have eq : i = j := by
    apply p.distinct hz
    cases b
    · exact he
    · have h' := congrArg (S.peer r) he
      rw [p.span_peer hz, p.span_peer hz] at h'
      exact Option.some.inj h'
  rw [eq]

def unitLayout : (G.E × Bool) ⊕ outer S r z ≃ units S r z :=
  Equiv.ofBijective (Sum.elim (Function.uncurry (p.unitOf hz)) Subtype.val) (by
    have ne (i : G.E × Bool) (j : outer S r z) : p.unitOf hz i.1 i.2 ≠ j.val := by
      intro eq
      have h := j.property
      rw [← eq, unitSpan_unitOf, p.span_peer hz] at h
      cases h
    constructor
    · rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (p.unitOf_inj hz he)
      · exact (ne i j he).elim
      · exact (ne j i he.symm).elim
      · exact congrArg Sum.inr (Subtype.ext he)
    · intro i
      rcases p.unit_cases hz i with he | ⟨e, b, rfl⟩
      · exact ⟨.inr ⟨i, he⟩, rfl⟩
      · exact ⟨.inl (e, b), rfl⟩)

include p in
theorem all_uniform (hm : ∀ a, S.peer r a = none → z ∣ S.width r a) (i j) :
    Parts.Uniform (BatchDescent.pattern S r i j) z := by
  intro k t
  let a : S.Span := ((i, j, k), t)
  change z ∣ S.width r a
  by_cases he : S.width r a = 0
  · rw [he]; exact dvd_zero _
  cases hp : S.peer r a with
  | none => exact hm _ hp
  | some v =>
    obtain ⟨⟨e, b⟩, h⟩ := p.found a (Nat.pos_of_ne_zero he) (by simp [hp])
    rw [← h, p.length]

private theorem localize {I J : Type} {U V : I → J → Type}
    (f : (Σ i, Σ j, U i j) ≃ Σ i, Σ j, V i j)
    (hf : ∀ x, (f x).1 = x.1 ∧ (f x).2.1 = x.2.1) (i : I) (j : J) :
    ∃ e : U i j ≃ V i j, ∀ x, f ⟨i, j, x⟩ = ⟨i, j, e x⟩ := by
  have hit (x : U i j) : ∃ y : V i j, f ⟨i, j, x⟩ = ⟨i, j, y⟩ := by
    have he := hf ⟨i, j, x⟩
    generalize f ⟨i, j, x⟩ = v at *
    obtain ⟨a, b, t⟩ := v
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨t, rfl⟩
  choose g hg using hit
  have bij : Function.Bijective g := by
    constructor
    · intro a b he
      have ht : f ⟨i, j, a⟩ = f ⟨i, j, b⟩ := by rw [hg, hg, he]
      simpa using f.injective ht
    · intro y
      obtain ⟨⟨a, b, x⟩, he⟩ := f.surjective ⟨i, j, y⟩
      have ht := hf ⟨a, b, x⟩
      rw [he] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨x, by simpa [hg] using he⟩
  exact ⟨Equiv.ofBijective g bij, hg⟩

variable {v q d : ℕ} {G' : HostNet F L h (bundleSize v q)}
  (p : S.Posting r G') (hz : 0 < bundleSize v q)
  (hm : ∀ a, S.peer r a = none → bundleSize v q ∣ S.width r a)
  {l : Inventory (2 ^ S.m) (2 ^ S.h) d}
  (ex : outer S r (bundleSize v q) ≃ Endpoints l)
  (hx : ∀ j, (ex j).1 = j.val.1 ∧ (ex j).2.1 = j.val.2.1)

include hm hx in
private theorem exists_pieces :
    ∃ b : Pieces S r (append (p.channels hz).inventory l) v q,
      (∀ i t, b.equiv (p.unitOf hz i t) = extendL _ l ((p.channels hz).point (i, t))) ∧
      ∀ j, b.equiv j.val = extendR (p.channels hz).inventory l (ex j) := by
  let A := p.channels hz
  let e := p.unitLayout hz
  let f := e.symm.trans ((A.point.sumCongr ex).trans (combined A.inventory l))
  have inner (i : G'.E × Bool) : f (p.unitOf hz i.1 i.2) = extendL A.inventory l (A.point i) := by
    change f (e (.inl i)) = _
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have out (i : outer S r (bundleSize v q)) : f i.val = extendR A.inventory l (ex i) := by
    change f (e (.inr i)) = _
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hf (i) : (f i).1 = i.1 ∧ (f i).2.1 = i.2.1 := by
    rcases p.unit_cases hz i with he | ⟨j, b, rfl⟩
    · rw [out ⟨i, he⟩]
      exact hx _
    · rw [inner (j, b)]
      exact ⟨rfl, rfl⟩
  choose g hg using localize f hf
  let b : Pieces S r (append A.inventory l) v q := ⟨p.all_uniform hm, g⟩
  have he (i) : b.equiv i = f i := by obtain ⟨s, t, i⟩ := i; exact (hg s t i).symm
  exact ⟨b, fun i t => (he _).trans (inner (i, t)), fun j => (he _).trans (out j)⟩

def pieces : Pieces S r (append (p.channels hz).inventory l) v q :=
  (p.exists_pieces hz hm ex hx).choose

theorem pieces_inner (i : G'.E) (b : Bool) :
    (p.pieces hz hm ex hx).equiv (p.unitOf hz i b) = extendL _ l ((p.channels hz).point (i, b)) :=
  (p.exists_pieces hz hm ex hx).choose_spec.1 i b

theorem pieces_outer (j : outer S r (bundleSize v q)) :
    (p.pieces hz hm ex hx).equiv j.val = extendR (p.channels hz).inventory l (ex j) :=
  (p.exists_pieces hz hm ex hx).choose_spec.2 j

end Assembly.Scheme.Posting
end Unification.OmegaNetworks
end

/-!
# Checking an injective scatter

A source presents its variable destination address. At each named
destination, a flag activates the opposite packet. Pairing checks
the flags as well as the transmitted payloads.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent

open Transcript Messages Install
open scoped Classical

variable {F X I J D : Type} {A j z w u : ℕ}

private theorem pairing (name : J ↪ Val (word A)) (e : I ↪ J) (r : I ⊕ J ↪ Fin (2 ^ j))
    (v : Fin (2 ^ j) → Val (row A z)) (active : J → Bool)
    (src : I → Val (word z)) (dst : J → Val (word z))
    (left : ∀ i, v (r (.inl i)) = assemble (true, false, name (e i)) (src i))
    (right : ∀ k, v (r (.inr k)) = assemble (active k, true, name k) (dst k))
    (pad : ∀ k, k ∉ Set.range r → v k = Lookup.zero _) :
    paired (List.ofFn v) ↔ (∀ k, active k = true ↔ k ∈ Set.range e) ∧ ∀ i, dst (e i) = src i := by
  constructor
  · intro h
    have mate (k) (hk : (v k).1 = true) : ∃ l, v (r l) = reverse A z (v k) := by
      have hs : reverse A z (v k) ∈ List.ofFn v :=
        h.subset (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨k, rfl⟩))
      obtain ⟨l, hl⟩ := List.mem_ofFn.mp hs
      by_cases h' : l ∈ Set.range r
      · obtain ⟨i, rfl⟩ := h'
        exact ⟨i, hl⟩
      rw [pad _ h'] at hl
      have he := congrArg Prod.fst hl
      change false = (v k).1 at he
      rw [hk] at he
      contradiction
    have send (i) : active (e i) = true ∧ dst (e i) = src i := by
      obtain ⟨k, hk⟩ := mate (r (.inl i)) (by rw [left]; rfl)
      rw [left, reverse_assemble] at hk
      cases k with
      | inl l =>
        rw [left] at hk
        have h' := congrArg (header A z) hk
        simp [header_assemble, opposite] at h'
      | inr l =>
        rw [right] at hk
        have h' := congrArg (header A z) hk
        simp [header_assemble, opposite] at h'
        obtain ⟨hflag, rfl⟩ := h'
        rw [hflag] at hk
        exact ⟨hflag, assemble_injective _ hk⟩
    refine ⟨fun k => ⟨fun hk => ?_, by rintro ⟨i, rfl⟩; exact (send i).1⟩, fun i => (send i).2⟩
    obtain ⟨l, hl⟩ := mate (r (.inr k)) (by rw [right]; exact hk)
    rw [right, hk, reverse_assemble] at hl
    cases l with
    | inl i =>
      rw [left] at hl
      have h' := congrArg (header A z) hl
      simp [header_assemble, opposite] at h'
      exact ⟨i, h'⟩
    | inr i =>
      rw [right] at hl
      have h' := congrArg (header A z) hl
      simp [header_assemble, opposite] at h'
  · rintro ⟨flags, payload⟩
    let g := ((Function.Embedding.refl I).sumMap e).trans r
    let s : Equiv.Perm (I ⊕ I) := Equiv.sumComm I I
    have on (i) := (flags (e i)).mpr ⟨i, rfl⟩
    have he : reverse A z ∘ v = v ∘ s.viaEmbedding g := by
      funext k
      simp only [Function.comp_apply]
      by_cases hk : k ∈ Set.range g
      · obtain ⟨p, rfl⟩ := hk
        rw [Equiv.Perm.viaEmbedding_apply]
        cases p with
        | inl i =>
          change reverse A z (v (r (.inl i))) = v (r (.inr (e i)))
          rw [left, right, on, payload, reverse_assemble]
          rfl
        | inr i =>
          change reverse A z (v (r (.inr (e i)))) = v (r (.inl i))
          rw [left, right, on, payload, reverse_assemble]
          rfl
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hk]
      by_cases hp : k ∈ Set.range r
      · obtain ⟨i | l, rfl⟩ := hp
        · exact (hk ⟨.inl i, rfl⟩).elim
        · have hoff : active l = false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨i, rfl⟩ := (flags l).mp h
            exact hk ⟨.inr i, rfl⟩
          rw [right, hoff, reverse_assemble]
          rfl
      rw [pad _ hp]
      rfl
    unfold paired
    rw [List.map_ofFn, he]
    exact Equiv.Perm.ofFn_comp_perm _ _

variable [Field F] [Fintype X] [Fintype J] [Fintype D]

private def blank (used : J → X ⊕ Bool) (dst : J → D → X ⊕ Bool) (x : X → Bool) :=
  ∀ v k, Sum.elim x id (used v) ≠ true → Sum.elim x id (dst v k) = false

private theorem blank_net (used : J → X ⊕ Bool) (dst : J → D → X ⊕ Bool) :
    Weight F (fun x => if blank used dst x then 1 else 0)
      (Fintype.card X + 70 * (Fintype.card J * Fintype.card D) + 17) := by
  let bad (x : X → Bool) (p : J × D) :=
    decide (Sum.elim x id (used p.1) ≠ true ∧ Sum.elim x id (dst p.1 p.2) ≠ false)
  have h : Depends bad 2 := by
    rintro ⟨v, k⟩
    obtain ⟨S, hS, hs⟩ := tap_depends used v
    obtain ⟨T, hT, ht⟩ := tap_depends (dst v) k
    refine ⟨S ∪ T, (Finset.card_union_le S T).trans (by omega), fun x y he => ?_⟩
    have h₁ := hs x y (fun i hi => he i (Finset.mem_union_left _ hi))
    have h₂ := ht x y (fun i hi => he i (Finset.mem_union_right _ hi))
    simp only [Function.comp_apply] at h₁ h₂
    simp only [bad, h₁, h₂]
  have net := ((h.bnet F).comp (BNet.any F (J × D))).weight
    (Weight.dense F Unit (fun v => if v () then 0 else 1))
  convert net using 1
  · funext x
    have e : (∃ p, bad x p = true) ↔ ¬ blank used dst x := by
      simp [bad, blank]
    simp only [Function.comp_apply, decide_eq_true_eq, e, ite_not]
  · simp [localCost]
    omega

theorem wide_mul {G : Set (Table F)} (hu : 3 ≤ u)
    {f g : (X → Bool) → F} {m n : ℕ} (hf : WideWeight F u G f m) (hg : WideWeight F u G g n) :
    WideWeight F u G (fun x => f x * g x) (4 * Fintype.card X + m + n) := by
  intro a i
  obtain ⟨v, hv, hf⟩ := hf a i
  obtain ⟨r, hr, hg⟩ := hg a i
  obtain ⟨d, hd, dup⟩ := DWide.of_dnet (L := G) hu (DNet.dup F a)
  rw [Fintype.card_congr i, card_slots]
  refine ⟨d + (v + r), by omega, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using dup.comp ((hf.par hg).post (.unit' _))

/-- A fixed checker works for every injective address assignment. It
forces values outside the image to zero and determines the use flags. -/
theorem scatter (F : Type) [Field F] [Fintype I] (name : J ↪ Val (word A))
    (addr : I → slots (word A) → X ⊕ Bool) (src : I → D → X ⊕ Bool)
    (dst : J → D → X ⊕ Bool) (used : J → X ⊕ Bool)
    (hj : w ≤ j) (hj' : j ≤ 2 * w) (hu : 3 ≤ u) (ha : 2 * 2 ^ j * (4 * w) ≤ u)
    (hh : A + Fintype.card D + 2 ≤ 4 * w) (hi : Fintype.card I + Fintype.card J ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F u (SortTables F w) f (10000 * (Fintype.card X + 2 ^ j * w)) ∧
      ∀ (x : X → Bool) (e : I ↪ J),
        (∀ i, bits (word A) (name (e i)) = Sum.elim x id ∘ addr i) →
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (src i k)) (fun _ => false) v
          then 1 else 0 := by
  let z := 4 * w - (A + 2)
  have hz : A + z + 2 = 4 * w := by unfold z; omega
  let r : I ⊕ J ↪ Fin (2 ^ j) := (Function.Embedding.nonempty_of_card_le (by simpa using hi)).some
  let p : D ↪ slots (word z) := (Function.Embedding.nonempty_of_card_le (by
    rw [card_slots, wd_word]; omega)).some
  let body (k : D → X ⊕ Bool) := Function.extend p k (fun _ => Sum.inr false)
  let head : I ⊕ J → slots (word (A + 2)) → X ⊕ Bool := Sum.elim
    (fun i => Sum.elim (fun _ => .inr true) (Sum.elim (fun _ => .inr false) (addr i)))
    (fun v => Sum.elim (fun _ => used v) (Sum.elim (fun _ => .inr true) (Sum.inr ∘ bits (word A) (name v))))
  let tap := Function.extend r (fun k => joinTap (head k) (body (Sum.elim src dst k)))
    (fun _ => Sum.inr ∘ bits (row A z) (Lookup.zero _))
  have net := wide_mul hu (packet F hj hj' hu (by rw [hz]; exact ha) (by omega) hz.le tap)
    (of_weight hu (blank_net (F := F) used dst))
  refine ⟨fun x => (if paired (packetRows tap x) then 1 else 0) *
    (if blank used dst x then 1 else 0), ?_, fun x e he => ?_⟩
  · intro a ix
    obtain ⟨n, hn, hnet⟩ := net a ix
    refine ⟨n, ?_, hnet⟩
    have hJD := Nat.mul_le_mul (show Fintype.card J ≤ 2 ^ j by omega)
      (show Fintype.card D ≤ 4 * w by omega)
    have hp := Nat.le_mul_of_pos_right (2 ^ j) (by omega : 0 < w)
    have hp' := Nat.two_pow_pos j
    ring_nf at hn hJD hp ⊢
    omega
  let val := Sum.elim x id
  let data (k : D → X ⊕ Bool) := (bits (word z)).symm (val ∘ body k)
  let v (k : Fin (2 ^ j)) := (bits (row A z)).symm (val ∘ tap k)
  have left (i) : v (r (.inl i)) = assemble (true, false, name (e i)) (data (src i)) := by
    unfold v tap
    rw [r.injective.extend_apply, decode_join]
    have hh : bits (word (A + 2)) (true, false, name (e i)) = val ∘ head (.inl i) := by
      funext k
      rcases k with _ | _ | k
      · rfl
      · rfl
      · exact congrFun (he i) k
    rw [← hh, Equiv.symm_apply_apply]
    rfl
  have right (k) : v (r (.inr k)) = assemble (val (used k), true, name k) (data (dst k)) := by
    unfold v tap
    rw [r.injective.extend_apply, decode_join]
    have hh : bits (word (A + 2)) (val (used k), true, name k) = val ∘ head (.inr k) := by
      funext l
      rcases l with _ | _ | l <;> rfl
    rw [← hh, Equiv.symm_apply_apply]
    rfl
  have pad (k) (hk : k ∉ Set.range r) : v k = Lookup.zero _ := by
    unfold v tap
    rw [Function.extend_apply' _ _ _ hk]
    exact (bits _).symm_apply_apply _
  have same (k l : D → X ⊕ Bool) : data k = data l ↔ ∀ i, val (k i) = val (l i) := by
    unfold data
    rw [(bits _).symm.injective.eq_iff]
    constructor
    · intro h i
      simpa [body, p.injective.extend_apply] using congrFun h (p i)
    · intro h
      funext j
      by_cases hj : j ∈ Set.range p
      · obtain ⟨i, rfl⟩ := hj
        simp [body, p.injective.extend_apply, h]
      · simp [body, Function.extend_apply' _ _ _ hj]
  have iff' : paired (packetRows tap x) ∧ blank used dst x ↔
      (∀ v, val (used v) = true ↔ v ∈ Set.range e) ∧
      ∀ v k, val (dst v k) = Function.extend e (fun i => val (src i k)) (fun _ => false) v := by
    change paired (List.ofFn v) ∧ _ ↔ _
    rw [pairing name e r v (val ∘ used) (data ∘ src) (data ∘ dst) left right pad]
    simp only [Function.comp_apply, same]
    constructor
    · rintro ⟨⟨flags, payload⟩, blank⟩
      refine ⟨flags, fun j k => ?_⟩
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        rw [e.injective.extend_apply, payload]
      · rw [Function.extend_apply' _ _ _ hj]
        exact blank j k (fun h => hj ((flags j).mp h))
    · rintro ⟨flags, payload⟩
      refine ⟨⟨flags, fun i k => ?_⟩, fun j k hj => ?_⟩
      · rw [payload, e.injective.extend_apply]
      · have h : j ∉ Set.range e := fun he => hj ((flags j).mpr he)
        exact (payload j k).trans (Function.extend_apply' _ _ _ h)
  simp only [ite_mul, one_mul, zero_mul, ← ite_and, iff']
  rfl

end Unification.OmegaNetworks.BatchDescent
end

/-!
# Pairing internal port rows

A key contains the two ordered hosts and a row ordinal shared by
both ends. Exterior slots use other lanes and never participate in
this test. Padding makes comparison of entire rows exact.
-/

noncomputable section
namespace Unification.OmegaNetworks

namespace BatchDescent.PackRows.Channels

variable {E : Type} [Fintype E] {H m d d' u v K n : ℕ}
    (A : Channels E H m d) {r : Inventory H m d'}
    (L : Layout (append A.inventory r) u v K) (hs : ∀ i, size (append A.inventory r i) u ≤ v)

include hs in
private theorem number_lt (i : E) : rank A.inventory (A.point (i, false)) / (2 * u) < v := by
  let a := append A.inventory r
  let t := extendL A.inventory r (A.point (i, false))
  have hl : rank a t / (2 * u) < ports (a t.1) u t.2.2.1 := (portRow a u t).2.2.isLt
  have hp : ports (a t.1) u t.2.2.1 ≤ size (a t.1) u := by
    have he := Finset.single_le_sum (f := ports (a t.1) u) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t.2.2.1)
    unfold size
    omega
  have hn := hl.trans_le (hp.trans (hs t.1))
  simpa only [a, t, rank_extendL] using hn

def label (_L : Layout (append A.inventory r) u v K) (hs : ∀ i, size (append A.inventory r i) u ≤ v)
    (x : E × Bool) : Bool × (Fin H × Fin H × Fin v) :=
  (x.2, A.host false x.1, A.host true x.1,
    ⟨rank A.inventory (A.point (x.1, false)) / (2 * u), A.number_lt hs _⟩)

private theorem same (x y : E × Bool) :
    A.label L hs x = A.label L hs y ↔ (A.loc L x.1 x.2).1 = (A.loc L y.1 y.2).1 := by
  rw [A.row_eq]
  simp [label, Prod.ext_iff, Fin.ext_iff]

variable (code : (Fin H × Fin H × Fin v) ↪ Val (word n))

def header (i : Address v K) :=
  Links.header (fun x : E × Bool => (A.loc L x.1 x.2).1) (A.label L hs) code i

theorem header_at (i : E) (b : Bool) :
    A.header L hs code (A.loc L i b).1 = (true, b, code (A.label L hs (i, b)).2) :=
  Links.header_at _ _ _ (A.same L hs) (i, b)

theorem header_other (j : Address v K) (hj : ∀ i b, (A.loc L i b).1 ≠ j) :
    A.header L hs code j = (false, false, Lookup.zero n) := by
  apply Links.header_other
  rintro ⟨⟨i, b⟩, he⟩
  exact hj i b he

theorem header_outer (t : Endpoints r) :
    A.header L hs code (L.portSlots (extendR A.inventory r t)).1 = (false, false, Lookup.zero n) := by
  apply header_other
  intro i b he
  exact channels_disjoint _ _ _ _ ((L.row_eq _ _).mp he).1.2

private theorem plan :
    ∃ plan : PacketPlan (Address v K) n, plan.head = A.header L hs code ∧
      ∀ i b, plan.peer (A.loc L i b).1 = (A.loc L i (!b)).1 := by
  obtain ⟨plan, hp, hr⟩ := Links.build_packet (fun x : E × Bool => (A.loc L x.1 x.2).1)
    (A.label L hs) code (A.same L hs) (fun x => ⟨(x.1, !x.2), rfl⟩)
  exact ⟨plan, hp, fun i b => hr (i, b) (i, !b) rfl⟩

end BatchDescent.PackRows.Channels
namespace Assembly.Scheme.Posting
open BatchDescent BatchDescent.PackRows Packing Coloring

variable {F T : Type} [Field F] {x y : Wire} {e : Fringe x y T} {h q v u K d n : ℕ}
    {S : Scheme F} {r : S.format.obj} {G : HostNet F e h (bundleSize v q)}
    (p : S.Posting r G) (hz : 0 < bundleSize v q)
    (hm : ∀ a, S.peer r a = none → bundleSize v q ∣ S.width r a)
    {l : Inventory (2 ^ S.m) (2 ^ S.h) d}
    (ex : outer S r (bundleSize v q) ≃ Endpoints l)
    (hx : ∀ j, (ex j).1 = j.val.1 ∧ (ex j).2.1 = j.val.2.1)
    (L : PackRows.Layout (append (p.channels hz).inventory l) u v K)
    (hs : ∀ i, size (append (p.channels hz).inventory l i) u ≤ v)
    (code : (Fin (2 ^ S.m) × Fin (2 ^ S.m) × Fin v) ↪ Val (word n))

theorem core_plan :
    let B := p.pieces hz hm ex hx
    ∃ plan : PacketPlan (Address v K) n, plan.head = (p.channels hz).header L hs code ∧
      ∀ y : Address v K × Row (Fin (2 * v)) (Fin (2 * u)) (Fin q) → Bool,
        Links.pad (B.inside L) y →
        ((∀ i, (plan.head i).1 = true → Function.curry y (plan.peer i) = Function.curry y i) ↔
          ∀ a b, S.Joins r a b → y (B.inside L a) = y (B.inside L b)) := by
  let B := p.pieces hz hm ex hx
  let A := p.channels hz
  let join := BatchDescent.join S r _ B.uniform
  let pin (i : G.E) (b : Bool) (t : Fin (bundleSize v q)) := join (p.unitOf hz i b, t)
  have loc (i b t) : B.inside L (pin i b t) =
      ((A.loc L i b).1, (A.loc L i b).2, finProdFinEquiv.symm t) := by
    unfold pin join
    rw [B.inside_join, p.pieces_inner]
    rfl
  have pair (i b t) : S.Joins r (pin i b t) (pin i (!b) t) := ⟨p.span_peer hz _ _, rfl⟩
  obtain ⟨plan, he, peer⟩ := A.plan L hs code
  refine ⟨plan, he, fun y hy => ?_⟩
  constructor
  · intro check s t hst
    obtain ⟨⟨s, i⟩, rfl⟩ := join.surjective s
    obtain ⟨⟨t, j⟩, rfl⟩ := join.surjective t
    obtain ⟨rfl, k, b, rfl, rfl⟩ := p.joined hz B.uniform hst
    have hh := check (A.loc L k b).1 (by rw [he, A.header_at])
    change y (B.inside L (pin k b i)) = y (B.inside L (pin k (!b) i))
    rw [loc, loc, ← A.col_eq L k b, ← peer]
    exact (congrFun hh _).symm
  · intro links
    have present (i : Address v K) (hi : (plan.head i).1 = true)
        (t : Row (Fin (2 * v)) (Fin (2 * u)) (Fin q)) (ht : y (i, t) = true) :
        y (plan.peer i, t) = true := by
      obtain ⟨a, ha⟩ : (i, t) ∈ Set.range (B.inside L) := by
        by_contra hh
        exact Bool.false_ne_true ((hy _ hh).symm.trans ht)
      obtain ⟨⟨a, j⟩, rfl⟩ := join.surjective a
      rcases p.unit_cases hz a with ha' | ⟨k, b, rfl⟩
      · have hf := show B.equiv a = _ from p.pieces_outer hz hm ex hx ⟨a, ha'⟩
        unfold join at ha
        rw [B.inside_join, hf] at ha
        rw [he, ← (Prod.mk.inj ha).1, A.header_outer] at hi
        cases hi
      · have hval := links _ _ (pair k b j)
        change B.inside L (pin k b j) = (i, t) at ha
        rw [loc] at ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
        rw [loc, loc, ← A.col_eq L k b, ← peer] at hval
        exact hval.symm.trans ht
    intro i hi
    have hp : (plan.head (plan.peer i)).1 = true := by rw [plan.pairs]; exact hi
    funext t
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => by simpa [plan.square] using present _ hp t h, present i hi t⟩

end Assembly.Scheme.Posting
end Unification.OmegaNetworks
end

/-!
# Generating the internal packet headers

The group of rows at a port shares a pair of host names. Local
lengths suffice to determine whether a row is active and to produce
its direction and ordinal. No payload bits enter these decisions.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows.Channels

variable {E : Type} [Fintype E] {H m d e u v K n : ℕ}

def decodeLane (j : Fin (2 * d)) : Bool × Fin d :=
  Prod.map finTwoEquiv id (finProdFinEquiv.symm j)

def source (d e u v : ℕ) (l : Lengths m (2 * d + e)) (j : Fin (2 * d + e)) (k : ℕ) :
    Option (Bool × Fin v) :=
  if h : j.val < 2 * d ∧ k < v ∧ k * (2 * u) < ∑ i, l i j then
    some ((decodeLane ⟨j.val, h.1⟩).1, ⟨k, h.2.1⟩)
  else none

def names (neighbor : Fin H → Fin d → Fin H) (i : Fin H) (j : Fin (2 * d + e)) : Fin H × Fin H :=
  if h : j.val < 2 * d then
    let lane := decodeLane ⟨j.val, h⟩
    let other := neighbor i lane.2
    if lane.1 then (other, i) else (i, other)
  else (i, i)

def fill (code : (Fin H × Fin H × Fin v) ↪ Val (word n)) (names : Fin H × Fin H) :
    Option (Bool × Fin v) → Val (word (n + 2))
  | some (b, k) => (true, b, code (names.1, names.2, k))
  | none => (false, false, Lookup.zero n)

variable (A : Channels E H m (2 * d)) {x : Inventory H m e}
    (L : Layout (append A.inventory x) u v K) (hs : ∀ i, size (append A.inventory x i) u ≤ v)
    (code : (Fin H × Fin H × Fin v) ↪ Val (word n))

def Names (neighbor : Fin H → Fin d → Fin H) : Prop :=
  ∀ i b, (decodeLane (A.lane b i)).1 = b ∧
    neighbor (A.host b i) (decodeLane (A.lane b i)).2 = A.host (!b) i

omit [Fintype E] in
private theorem names_at (neighbor : Fin H → Fin d → Fin H) (hn : A.Names neighbor)
    (i : E) (b : Bool) :
    names neighbor (A.host b i) (Fin.castAdd e (A.lane b i)) = (A.host false i, A.host true i) := by
  unfold names
  rw [dite_eq_left (show (Fin.castAdd e (A.lane b i)).val < 2 * d from (A.lane b i).isLt)]
  change (if (decodeLane (A.lane b i)).1 then _ else _) = _
  rw [(hn i b).1]
  cases b
  · exact Prod.ext rfl (hn i false).2
  · exact Prod.ext (hn i true).2 rfl

private theorem rank_lt {d' : ℕ} (l : Inventory H m d') (t : Endpoints l) :
    rank l t < ∑ i, l t.1 i t.2.2.1 :=
  (order (port (l t.1) t.2.2.1) ⟨t.2.1, t.2.2.2⟩).isLt

private theorem live (i : Fin H) (j : Fin (2 * d + e)) (k : Fin (ports (append A.inventory x i) u j))
    (hu : 0 < u) (hj : j.val < 2 * d) (hk : k.val * (2 * u) < ∑ t, append A.inventory x i t j) :
    ∃ t b, (A.loc L t b).1 = L.portLoc ⟨i, j, k⟩ := by
  let l : Fin (2 * d) := ⟨j.val, hj⟩
  have he : Fin.castAdd e l = j := rfl
  have hv : k.val * (2 * u) < ∑ t, port (A.inventory i) l t := by
    simpa only [← he, append_left, port] using hk
  let o := order (port (A.inventory i) l)
  let p := o.symm ⟨_, hv⟩
  let q : Endpoints A.inventory := ⟨i, p.1, l, p.2⟩
  have hr : rank A.inventory q = k.val * (2 * u) := congrArg Fin.val (o.apply_symm_apply ⟨_, hv⟩)
  obtain ⟨⟨t, b⟩, hb⟩ := A.point.surjective q
  refine ⟨t, b, ?_⟩
  unfold loc
  rw [hb, L.locate]
  apply congrArg L.portLoc
  change (⟨i, j, _⟩ : PortRows (append A.inventory x) u) = _
  apply congrArg (fun q => (⟨i, j, q⟩ : PortRows (append A.inventory x) u))
  apply Fin.ext
  change rank _ (extendL A.inventory x q) / (2 * u) = k.val
  rw [rank_extendL, hr, Nat.mul_div_cancel _ (by omega)]

theorem header_eq_fill (hu : 0 < u) (neighbor : Fin H → Fin d → Fin H) (hn : A.Names neighbor)
    (i : Fin H) (j : Fin (2 * d + e)) (k : Fin (ports (append A.inventory x i) u j)) :
    A.header L hs code (L.portLoc ⟨i, j, k⟩) = fill code (names neighbor i j)
      (source d e u v (append A.inventory x i) j k.val) := by
  classical
  by_cases occurs : ∃ t b, (A.loc L t b).1 = L.portLoc ⟨i, j, k⟩
  · obtain ⟨t, b, he⟩ := occurs
    let s := extendL A.inventory x (A.point (t, b))
    have hp : portRow _ u s = ⟨i, j, k⟩ := L.portLoc.injective ((L.locate s).symm.trans he)
    have hi : A.host b t = i := congrArg Sigma.fst hp
    have hj : Fin.castAdd e (A.lane b t) = j := congrArg (·.2.1) hp
    have hk : rank _ s / (2 * u) = k.val := congrArg (·.2.2.val) hp
    have hl : (A.label L hs (t, b)).2.2.2.val = k.val := by
      simpa only [label, s, rank_extendL, A.rank_eq t b] using hk
    have hok : j.val < 2 * d ∧ k.val < v ∧ k.val * (2 * u) < ∑ a, append A.inventory x i a j := by
      refine ⟨hj ▸ (A.lane b t).isLt, hl ▸ (A.label L hs (t, b)).2.2.2.isLt, ?_⟩
      have h := (Nat.div_mul_le_self (rank _ s) (2 * u)).trans_lt (rank_lt _ s)
      rw [hk, show s.2.2.1 = j from hj, show s.1 = i from hi] at h
      exact h
    rw [← he, header_at, source, dite_eq_left hok, fill]
    have eq : (⟨j.val, hok.1⟩ : Fin (2 * d)) = A.lane b t :=
      Fin.ext (congrArg (fun z : Fin (2 * d + e) => z.val) hj.symm)
    have names_eq : names neighbor i j = (A.host false t, A.host true t) := by
      rw [← hi, ← hj, A.names_at neighbor hn]
    rw [names_eq, eq, (hn t b).1, show (⟨k.val, hok.2.1⟩ : Fin v) = _ from Fin.ext hl.symm]
    rfl
  · have he : ∀ t b, (A.loc L t b).1 ≠ L.portLoc ⟨i, j, k⟩ := fun t b hh => occurs ⟨t, b, hh⟩
    have no : ¬ (j.val < 2 * d ∧ k.val < v ∧ k.val * (2 * u) < ∑ t, append A.inventory x i t j) :=
      fun h => occurs (A.live L i j k hu h.1 h.2.2)
    rw [source, dite_eq_right no, fill, A.header_other L hs code _ he]

theorem header_absent (i : Address v K) (h : i ∉ Set.range L.portLoc) :
    A.header L hs code i = (false, false, Lookup.zero n) := by
  apply header_other
  intro e b he
  exact h ⟨_, (L.locate _).symm.trans he⟩

end Unification.OmegaNetworks.BatchDescent.PackRows.Channels

namespace Unification.OmegaNetworks.Assembly.Scheme.Posting
open BatchDescent BatchDescent.PackRows Packing Coloring

variable {F T : Type} [Field F] {x y : Wire} {f : Fringe x y T} {h z : ℕ}
    {S : Scheme F} {r : S.format.obj} {G : HostNet F f h z} (p : S.Posting r G) (hz : 0 < z)

theorem names : (p.channels hz).Names (fun i => (r i).1) := by
  intro i b
  simp only [channels, lane, Channels.decodeLane, Equiv.symm_apply_apply,
    Prod.map, Equiv.apply_symm_apply, id_eq, true_and]
  exact p.neighbor hz i b

theorem header_eq_fill {d u v K n : ℕ} {l : Inventory (2 ^ S.m) (2 ^ S.h) d}
    (L : PackRows.Layout (append (p.channels hz).inventory l) u v K)
    (hs : ∀ i, size (append (p.channels hz).inventory l i) u ≤ v)
    (code : (Fin (2 ^ S.m) × Fin (2 ^ S.m) × Fin v) ↪ Val (word n)) (hu : 0 < u)
    (i : B S.m) (j : Fin (2 * 2 ^ S.d + d)) (k : Fin (ports (append (p.channels hz).inventory l i) u j)) :
    (p.channels hz).header L hs code (L.portLoc ⟨i, j, k⟩) =
      Channels.fill code (Channels.names (fun i => (r i).1) i j)
        (Channels.source (2 ^ S.d) d u v (append (p.channels hz).inventory l i) j k.val) :=
  (p.channels hz).header_eq_fill L hs code hu _ (p.names hz) i j k

end Unification.OmegaNetworks.Assembly.Scheme.Posting
end

/-!
# Evaluating all terminal tables and checking the internal links

Port rows, including padding, are actual bits on the common tape.
A single tensor works for every layout described on that tape.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows
open Assembly Coloring Transcript Classical

abbrev Body (u v p : ℕ) := Row (Fin (2 * v)) (Fin (2 * u)) (Fin p)
abbrev Tape (u v K p : ℕ) := Address v K × Body u v p

variable {F X : Type} {S : Scheme F} {r : S.format.obj}
    {u v K p d a : ℕ} {l : Inventory (2 ^ S.m) (2 ^ S.h) d}

theorem pad_iff (A : Pieces S r l v p) (L : PackRows.Layout l u v K)
    (y : Tape u v K p → Bool) :
    Links.pad (A.inside L) y ↔ L.Padded (fun i t => y (i.1, i.2, t)) := by
  have eq (i : Address v K × Fin (2 * u)) (t : Payload v (Fin p)) :
      (i.1, i.2, t) ∈ Set.range (A.inside L) ↔ i ∈ Set.range L.portSlots := by
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨(A.slots q).1, congrArg (fun j => (j.1, j.2.1)) hq⟩
    · rintro ⟨q, rfl⟩
      refine ⟨A.slots.symm (q, t), ?_⟩
      unfold Pieces.inside
      simp
  constructor
  · exact fun h i hi t => h (i.1, i.2, t) (mt (eq _ _).mp hi)
  · rintro h ⟨j, k, t⟩ he
    exact h (j, k) (mt (eq _ _).mpr he) t

structure Wires (S : Scheme F) (u v K p a : ℕ) (X : Type) where
  control : Fin K → Route v u → X ⊕ Bool
  format : Address v K → Tag (2 ^ S.h) S.ℓ u → X ⊕ Bool
  head : Address v K → slots (word (a + 2)) → X ⊕ Bool
  body : Tape u v K p → X ⊕ Bool

namespace Wires
variable (t : Wires S u v K p a X)

def port (i : Fin K) (s : Socket v u) (b : Payload v (Fin p)) :=
  t.body ((i, s.1), s.2, b)

def read (x : X → Bool) : Tape u v K p → Bool := Sum.elim x id ∘ t.body

def Supplied (A : Pieces S r l v p) (ha : Pieces.Room (l := l) (u := u))
    (L : PackRows.Layout l u v K) (heads : Address v K → Val (word (a + 2))) (x : X → Bool) : Prop :=
  (∀ g, Sum.elim x id ∘ t.control g = L.moves g) ∧
  (∀ i, Sum.elim x id ∘ t.format i = L.format (A.index ha) (labels S r) i) ∧
  ∀ i, bits (word (a + 2)) (heads i) = Sum.elim x id ∘ t.head i

variable [Field F]

def test (A : Pieces S r l v p) (L : PackRows.Layout l u v K)
    (π : PacketPlan (Address v K) a) (x : X → Bool) : F :=
  let y := t.read x
  if Links.pad (A.inside L) y ∧
      (∀ i, (π.head i).1 = true → Function.curry y (π.peer i) = Function.curry y i)
    then ∏ j, S.table r j (y ∘ A.inside L ∘ S.port r j) else 0

structure Fits (S : Scheme F) (u v K p a w j cap : ℕ) : Prop where
  lower : w ≤ j
  upper : j + 1 ≤ 2 * w
  gates : 3 ≤ cap
  large : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap
  slots : K * (2 * v) ≤ 2 ^ j
  move : (4 * v * u) ^ 2 + 2 * (2 * u * bundleSize v p) < j
  table : 2 ^ S.h * (1 + S.ℓ + 2 * u ^ 2) + 2 * u * bundleSize v p < j
  wide : w ≤ a + 2 * u * bundleSize v p + 2
  narrow : a + 2 * u * bundleSize v p + 2 ≤ 4 * w

theorem service [Fintype X] {w j cap : ℕ} (ok : Fits S u v K p a w j cap) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f
        (500000 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (r : S.format.obj) (d : ℕ) (l : Inventory (2 ^ S.m) (2 ^ S.h) d)
        (A : Pieces S r l v p) (ha : Pieces.Room (l := l) (u := u))
        (L : PackRows.Layout l u v K) (π : PacketPlan (Address v K) a) x,
        t.Supplied A ha L π.head x → f x = t.test A L π x := by
  have ar : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap := by
    apply le_trans _ ok.large
    have := ok.upper
    gcongr; omega
  have ht : Fintype.card (Body u v p) = 2 * u * bundleSize v p := by simp [Body, bundleSize]
  have rows : Fintype.card (Address v K) ≤ 2 ^ j := by simpa using ok.slots
  have move : Fintype.card (Route v u) + 2 * Fintype.card (Body u v p) < j := by
    rw [width_route, ht]; exact ok.move
  have ev : Fintype.card (Tag (2 ^ S.h) S.ℓ u) + Fintype.card (Body u v p) < j := by
    rw [width_tag, ht]; exact ok.table
  have h₁ := (packTables (entry S u v p) t.control t.format t.port).reassemble
    ok.lower ok.upper ok.gates ar move ev rows
  have h₂ := packed_zero (F := F) t.control t.port ok.lower ok.upper ok.gates ar
    (show Fintype.card (Route v u) + Fintype.card (Body u v p) < j by omega) rows
  let e : slots (word (2 * u * bundleSize v p)) ≃ Body u v p :=
    Fintype.equivOfCardEq (by rw [card_slots, wd_word, ht])
  obtain ⟨g, h₃, hg⟩ := packet_plan F ok.lower (by have := ok.upper; omega) ok.gates
    (show 2 * 2 ^ j * (a + 2 * u * bundleSize v p + 2) ≤ cap by
      apply le_trans _ ok.large
      have := ok.upper
      have := ok.narrow
      gcongr; omega) ok.wide ok.narrow rows t.head (fun i k => t.body (i, e k))
  have H := wide_mul ok.gates h₂ (wide_mul ok.gates h₃ h₁)
  refine ⟨fun x => zeroTest F t.control t.port x *
    (g x * (packTables (entry S u v p) t.control t.format t.port).value x), ?_, ?_⟩
  · intro b i
    obtain ⟨m, hm, hm'⟩ := H b i
    refine ⟨m, ?_, hm'⟩
    have := Nat.mul_le_mul_left (2 ^ j) ok.upper
    linarith
  · rintro r d l A ha L π x ⟨hc, hf, hh⟩
    let y := t.read x
    have check (i k : Address v K) :
        (Sum.elim x id ∘ (fun b => t.body (i, e b))) =
          (Sum.elim x id ∘ (fun b => t.body (k, e b))) ↔
        Function.curry y i = Function.curry y k := by
      constructor
      · intro h
        funext b
        obtain ⟨b, rfl⟩ := e.surjective b
        exact congrFun h b
      · exact fun h => congrArg (· ∘ e) h
    have padded : L.Padded (readPort t.port x) ↔ Links.pad (A.inside L) y :=
      (pad_iff A L y).symm
    have value : (packTables (entry S u v p) t.control t.format t.port).value x =
        ∏ i, S.table r i (y ∘ A.inside L ∘ S.port r i) :=
      (packed_value L (A.index ha) _ x hc hf).trans (A.product ha L y)
    dsimp only
    rw [zeroTest_eq (F := F) L x hc, hg x π hh, value]
    simp only [check, padded, test, y, ite_mul, one_mul, zero_mul, ite_and]

end Wires
end Unification.OmegaNetworks.BatchDescent.PackRows
end
