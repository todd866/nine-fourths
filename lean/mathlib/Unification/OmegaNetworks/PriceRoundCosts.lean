-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceRestart
import Mathlib.Data.Nat.Log

open Unification.OmegaNetworks.Compression.Rounds

/-! # Quantitative reduction bounds for one subround and one reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open HostNet

variable {F : Type} [Field F]

def Gadget.ratio (P : Gadget F) : ℝ := 1 - 1 / (8 * (P.b : ℝ))

theorem Gadget.ratio_bounds (P : Gadget F) : 0 ≤ P.ratio ∧ P.ratio < 1 := by
  have hp : (1 : ℝ) ≤ P.b := by exact_mod_cast P.pos
  have hb : 1 ≤ 8 * (P.b : ℝ) := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr hb), sub_lt_self _ (by positivity)⟩

def degreePower : ℕ := 2700

namespace Reduction

private theorem cubic {D : ℕ} (h : 3 ≤ D) : 4 * D ≤ D ^ 3 := by
  have hs : 4 ≤ D ^ 2 := by nlinarith
  exact (Nat.mul_le_mul_right D hs).trans_eq (pow_succ _ _).symm

theorem power_growth {D : ℕ} (hd : 3 ≤ D) (n z : ℕ) (hz : z = 3 * n) : (4 * D) ^ n ≤ D ^ z := by
  subst z
  rw [pow_mul]
  exact Nat.pow_le_pow_left (cubic hd) _

theorem degree_reset {D Y : ℕ} (hD : 3 ≤ D) :
    3 + terminalWidth D Y ≤ D ^ (900 + Y + 1) := by
  have a : (4 * D) ^ 300 ≤ D ^ 900 := power_growth hD 300 900 rfl
  have b : Y ≤ D ^ Y := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have c : 3 ≤ D ^ (900 + Y) := hD.trans (Nat.le_self_pow (by omega) _)
  have ht : terminalWidth D Y ≤ D ^ (900 + Y) := by
    rw [pow_add]
    exact Nat.mul_le_mul a b
  rw [pow_succ]
  exact (Nat.add_le_add c ht).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))

end Reduction
end Unification.OmegaNetworks.Compression.Packing
end

section
/-!
# Choosing the number of subrounds and the rotor

Choose a sufficiently small tagged-permutation exponent, then let the
number of subrounds grow in fixed strides. The address length grows
exponentially in the number of strides. Its small power grows as
`2 ^ i`, which the contraction absorbs geometrically.
-/

namespace Unification.OmegaNetworks.Compression.Packing
open Filter

private theorem enough_rows (D k t : ℕ) (ht : 0 < t) (Δ : ℕ) (hΔ : Δ ≤ D ^ (k ^ t)) :
    4 * Δ * 2 ^ (64 * Nat.clog 2 (2 * Δ)) ≤ 2 ^ (2 ^ (131 * (D + 1) * (k + 1) * t)) := by
  let j := (D + 1) * (k + 1) ^ t
  have hj : 0 < j := by unfold j; positivity
  have hd : Δ ≤ 2 ^ j := calc
    _ ≤ D ^ (k ^ t) := hΔ
    _ ≤ (2 ^ D) ^ (k ^ t) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ 2 ^ j := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul (Nat.le_succ D) (Nat.pow_le_pow_left (Nat.le_succ k) _))
  have hl : Nat.clog 2 (2 * Δ) ≤ j + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  have hy : 131 * j ≤ 2 ^ (131 * (D + 1) * (k + 1) * t) := calc
    _ ≤ (131 * (D + 1) * (k + 1)) ^ t := by
      rw [mul_pow]
      simpa only [j, mul_assoc] using
        Nat.mul_le_mul_right ((k + 1) ^ t) (Nat.le_self_pow ht.ne' (131 * (D + 1)))
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  calc
    _ ≤ 2 ^ 2 * 2 ^ j * 2 ^ (64 * Nat.clog 2 (2 * Δ)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hd)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Either source of inexpensive rotors supplies arbitrarily large
address lengths with a polynomially bounded payload. -/
private theorem frequent_tag {F : Type} [Field F] (tag : Radix.WideTag F ∨ ¬Tagged.Hard F)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (A : ℕ) (C : ℝ), ∀ n : ℕ, ∃ y m : ℕ, 0 < y ∧ n ≤ y ∧ Radix.Tag F y (y ^ A) m ∧
      (m : ℝ) ≤ C * (2 : ℝ) ^ y * (y ^ A : ℕ) * (y : ℝ) ^ ζ := by
  rcases tag with h | h
  · obtain ⟨A, _, C, h⟩ := h ζ hζ
    refine ⟨A, C, fun n => ?_⟩
    obtain ⟨m, hm, hc⟩ := h (n + 1) _ (by omega) le_rfl
    exact ⟨n + 1, m, by omega, by omega, hm, hc⟩
  refine ⟨1, 1, fun n => ?_⟩
  simp only [pow_one, one_mul]
  by_contra! bad
  apply h
  refine ⟨ζ, hζ, ?_⟩
  filter_upwards [eventually_gt_atTop n] with y hy m hm
  exact (bad y m (by omega) hy.le hm).le

/-- Choose the contraction count from the available address length.
Even an arbitrarily sparse sequence of good lengths suffices. -/
theorem choose_rotor {F : Type} [Field F] (tag : Radix.WideTag F ∨ ¬Tagged.Hard F) (D k : ℕ)
    (ρ B : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hB : 0 ≤ B) :
    ∃ (t y w : ℕ) (R : Rotor F (2 ^ y) w) (c : ℝ),
      0 < t ∧ 0 < w ∧ 1 ≤ c ∧
      (Fintype.card R.V : ℝ) + Fintype.card R.E ≤ c * (2 : ℝ) ^ y * w ∧
      (∀ Δ ≤ D ^ (k ^ t), 4 * Δ * 2 ^ (64 * Nat.clog 2 (2 * Δ)) ≤ 2 ^ y) ∧
      B * (1 + c + Nat.clog 2 w) * ρ ^ t ≤ 1 / 2 := by
  let b := 131 * (D + 1) * (k + 1)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨p, hp, hsmall⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ').eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 4))).exists
  let ζ : ℝ := 1 / ((b : ℝ) * p)
  have hζ : 0 < ζ := by unfold ζ; positivity
  obtain ⟨A, C, htag⟩ := frequent_tag tag hζ
  let K := B * (2 + 6 * |C| + b * p * A)
  have tend := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 2 * ρ ^ p by positivity)
    (show 2 * ρ ^ p < 1 by linarith)
  have lim := tend.const_mul K
  rw [mul_zero] at lim
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (lim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)))
  let u := 2 ^ (b * p)
  have hu : 1 < u := one_lt_pow₀ (by decide) (Nat.mul_pos hb hp).ne'
  obtain ⟨y, m, hy, hlo, hnet, hs⟩ := htag (u ^ i₀)
  let i := Nat.log u y
  obtain ⟨hi, hdec⟩ := hi₀ i (Nat.le_log_of_pow_le hu hlo)
  let t := p * i
  have ht : 0 < t := Nat.mul_pos hp hi
  have low : 2 ^ (b * t) ≤ y := by
    rw [show b * t = (b * p) * i from (mul_assoc _ _ _).symm, pow_mul]
    exact Nat.pow_log_le_self u hy.ne'
  have up : y ≤ 2 ^ (b * p * (i + 1)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_of_log_lt hu (Nat.lt_succ_self i)).le
  have scale : (y : ℝ) ^ ζ ≤ 2 * (2 : ℝ) ^ i := calc
    _ ≤ ((2 : ℝ) ^ (b * p * (i + 1))) ^ ζ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast up) hζ.le
    _ = (2 : ℝ) ^ (i + 1) := by
      rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast 2 (i + 1)]
      congr 1
      simp only [ζ, Nat.cast_mul]
      field_simp
    _ = _ := pow_succ' _ _
  have clog : Nat.clog 2 (y ^ A) ≤ b * p * A * 2 ^ i := by
    apply Nat.clog_le_of_le_pow
    refine (Nat.pow_le_pow_left up A).trans ?_
    rw [← pow_mul, mul_right_comm (b * p)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
  obtain ⟨R, hv, he⟩ := Rotor.of_tag hnet
  let c := 1 + 6 * |C| * (2 : ℝ) ^ i
  refine ⟨t, y, y ^ A, R, c, ht, by positivity, le_add_of_nonneg_right (by positivity), ?_, ?_, ?_⟩
  · rw [hv]
    have hem : (Fintype.card R.E : ℝ) ≤ 2 * m := by
      exact_mod_cast (show Fintype.card R.E ≤ 2 * m by omega)
    calc
      _ ≤ 3 * (m : ℝ) := by linarith
      _ ≤ 3 * (|C| * (2 : ℝ) ^ y * (y ^ A : ℕ) * (2 * (2 : ℝ) ^ i)) := by
        apply mul_le_mul_of_nonneg_left (hs.trans ?_) (by norm_num)
        gcongr
        exact le_abs_self _
      _ ≤ _ := by unfold c; nlinarith [show 0 ≤ (2 : ℝ) ^ y * (y ^ A : ℕ) by positivity]
  · intro Δ hΔ
    exact (enough_rows D k t ht Δ hΔ).trans (Nat.pow_le_pow_right (by decide) low)
  · have ha : (Nat.clog 2 (y ^ A) : ℝ) ≤ (b : ℝ) * p * A * (2 : ℝ) ^ i := by exact_mod_cast clog
    have hfact : 1 + c + Nat.clog 2 (y ^ A) ≤ (2 + 6 * |C| + (b : ℝ) * p * A) * (2 : ℝ) ^ i := by
      unfold c
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i)]
    calc
      _ ≤ B * ((2 + 6 * |C| + (b : ℝ) * p * A) * (2 : ℝ) ^ i) * ρ ^ t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfact hB) (by positivity)
      _ = K * (2 * ρ ^ p) ^ i := by simp only [t, K, mul_pow, pow_mul, mul_assoc]
      _ ≤ _ := hdec.le

end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Packing the occurrences into sphere cells

First treat the group number as a host coordinate. Split it off again
after choosing simultaneous balanced partitions. The candidate host
is common to all groups, while the occupied cells can vary.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds
open Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h a g D T : ℕ} {L θ : ℝ}
variable (P : Board F x y h)

structure Cells (a g D T : ℕ) (L : ℝ) where
  V : Type
  [fv : Fintype V]
  seats : Fintype.card V * 2 ^ a ≤ 2 * P.seats
  A : Type
  [fa : Fintype A]
  size : (Fintype.card A : ℝ) * D * T ≤ 17 * L
  site : A ↪ V × Cell a
  cell : P.diagram.V → A
  mass : ∀ c, push cell P.charge c ≤ (D : ℝ) * T
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  degree : ∀ v, (adj v).card ≤ g
  edge : ∀ e, let q := site (cell (P.diagram.source e))
    let p := site (cell (P.diagram.target e))
    p.2 = q.2 ∧ p.1 ∈ adj q.1

attribute [instance] Cells.fv Cells.fa

theorem Board.charge_nonneg (v : P.diagram.V) : 0 ≤ P.charge v :=
  (Nat.cast_nonneg _).trans (P.cover v)

abbrev Board.groupLoad (a : ℕ) (ha : a ≤ h) (v : P.V × Cell a) (i : Cell (h - a)) :=
  push (splitAddr P.V a ha ∘ P.place) P.charge (v, i)

abbrev Board.Plan (a : ℕ) (ha : a ≤ h) (g D T : ℕ) :=
  Grouping (inGroup a P.adj) (inGroup a P.adj) g g 1 ((D : ℝ) * T / 2) (P.groupLoad a ha)

theorem Board.groupBound (ha : a ≤ h) (ok : P.Ready g D T L θ) (v : P.V × Cell a) (i : Cell (h - a)) :
    0 ≤ P.groupLoad a ha v i ∧ P.groupLoad a ha v i ≤ (D : ℝ) * T / 2 := by
  refine ⟨push_nonneg _ _ P.charge_nonneg _, ?_⟩
  exact push_max _ (fun _ => True) P.charge _ (by positivity) (fun v => (ok.2.2.2 v).1)
    (by simp) ((splitAddr _ a ha).injective.comp P.one).injOn _

private theorem inGroup_sym (v z : P.V × Cell a) (hz : z ∈ inGroup a P.adj v) :
    v ∈ inGroup a P.adj z := by
  obtain ⟨he, hb⟩ := (mem_inGroup _ _ _ _).mp hz
  exact (mem_inGroup _ _ _ _).mpr ⟨P.sym _ _ he, hb.symm⟩

def Board.withCells (hg : 0 < g) (hD : 0 < D) (hT : 0 < T) (ha : a < h) (ok : P.Ready g D T L θ)
    (slack : (P.seats : ℝ) * D * T ≤ L * (2 : ℝ) ^ (h - a))
    (G : P.Plan a ha.le g D T) : Cells P a ((4 * g) ^ 300) D T L := by
  let f := splitAddr P.V a ha.le ∘ P.place
  let w v i := push f P.charge (v, i)
  let N := inGroup a P.adj
  let B := (D : ℝ) * T / 2
  have hb : 0 < B := by unfold B; positivity
  let loc (p : (P.V × Cell a) × Cell (h - a)) := G.loc p.1 p.2
  let place : G.Colony ↪ Site P.V (h - a) × Cell a :=
    ⟨splitSite ∘ G.site, splitSite.injective.comp G.site_injective⟩
  have eq : (2 : ℝ) ^ 1 * B = (D : ℝ) * T := by unfold B; ring
  have count : (Fintype.card G.Colony : ℝ) * D * T ≤ 17 * L := by
    have total : (∑ v, ∑ i, w v i) ≤ L := by
      rw [← Fintype.sum_prod_type (push f P.charge), sum_push]
      exact ok.2.1
    have hs : (Fintype.card (P.V × Cell a) : ℝ) * ((D : ℝ) * T) ≤ L := by
      apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ (h - a))
      refine le_trans ?_ slack
      simp only [Board.seats, Fintype.card_prod, card_cell, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have he : (2 : ℝ) ^ a * 2 ^ (h - a) = 2 ^ h := by rw [← pow_add, Nat.add_sub_of_le ha.le]
      rw [← he]
      exact le_of_eq (by ring)
    have hm := G.card_bound
    change (Fintype.card G.Colony : ℝ) ≤ Fintype.card (P.V × Cell a) + 16 * (∑ v, ∑ i, w v i) / ((2 : ℝ) ^ 1 * B) at hm
    rw [eq] at hm
    have ht := mul_le_mul_of_nonneg_right hm (show 0 ≤ (D : ℝ) * T by positivity)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at ht
    linarith
  refine {
    V := Site P.V (h - a)
    seats := ?_
    A := G.Colony
    size := count
    site := place
    cell := loc ∘ f
    mass := ?_
    adj := near P.adj g
    sym := near_symm P.sym g
    degree := near_card P.adj g hg ok.1
    edge := ?_ }
  · refine (Nat.mul_le_mul_right _ (Site.card P.V (h - a))).trans_eq ?_
    unfold Board.seats
    have he : (2 : ℕ) ^ (h - a) * 2 ^ a = 2 ^ h := by rw [← pow_add, Nat.sub_add_cancel ha.le]
    rw [← he]
    ring
  · intro c
    rw [← push_comp]
    refine le_trans ?_ eq.le
    have hm := G.here_load hb.le (G.site c)
    simp only [Grouping.here, G.site_injective.eq_iff] at hm
    refine le_trans ?_ hm
    exact sum_le_sum (fun p _ => by unfold loc; split_ifs <;> rfl)
  · intro e
    let v := P.place (P.diagram.source e)
    let z := P.place (P.diagram.target e)
    obtain ⟨he, hz⟩ := P.edge e
    change z.2 = v.2 at he
    have h' : (z.1, ancestor ha.le z.2) ∈ N (v.1, ancestor ha.le v.2) :=
      (mem_inGroup _ _ _ _).mpr ⟨hz, congrArg (ancestor ha.le) he⟩
    have hd := G.here_full (inGroup_sym P) le_rfl h' (suffix a v.2)
    have hm := split_near P.adj g hd
    change (splitSite (G.here (z.1, ancestor ha.le z.2) (suffix a z.2))).2 = _ ∧
      (splitSite (G.here (z.1, ancestor ha.le z.2) (suffix a z.2))).1 ∈ _
    rw [congrArg (suffix a) he]
    exact ⟨hm.1.symm, hm.2⟩

theorem cells (hg : 0 < g) (hD : 0 < D) (hT : 0 < T) (ha : a < h) (ok : P.Ready g D T L θ)
    (slack : (P.seats : ℝ) * D * T ≤ L * (2 : ℝ) ^ (h - a)) :
    Nonempty (Cells P a ((4 * g) ^ 300) D T L) := by
  let N := inGroup a P.adj
  have hd v : (N v).card ≤ g := by simpa [N, inGroup] using ok.1 v.1
  obtain ⟨G⟩ := pack_group N N g g hg hg (inGroup_sym P) (inGroup_sym P) (fun _ => subset_rfl) hd hd
    (le_refl 1) (by omega : 1 ≤ h - a) _ (by positivity) _ (P.groupBound ha.le ok)
  exact ⟨P.withCells hg hD hT ha ok slack G⟩

end Unification.OmegaNetworks.Compression.Rounds
end

/-!
# Moving exterior bits to identity stations

Introduce one identity per exterior bit. Coarsening these by cell gives
one immobile station in each cell that has exterior ports.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds
open Packing Finset
open scoped Classical

variable {F V : Type} [Field F] {x y : Wire}

private def forget (T : Type) : (Σ _ : T, Unit) ≃ T where
  toFun := Sigma.fst
  invFun t := ⟨t, ()⟩
  left_inv _ := rfl
  right_inv _ := rfl

def ident (F : Type) [Field F] (x y : Wire) : Border F (slots x ⊕ slots y) x y x y where
  table _ := ⟨.bit, .bit, fun i j => if i = j then 1 else 0⟩
  src := forget _
  dst := (forget _).trans (Equiv.sumComm _ _)

theorem ident_tensor (t : slots x ⊕ slots y) : (ident F x y).tensor t = t := by
  cases t <;> rfl

private theorem weight_ident (s u : Val x) (t v : Val y) :
    (ident F x y).weight s t u v = if s = u ∧ t = v then 1 else 0 := by
  unfold Border.weight
  rw [Fintype.prod_sum_type]
  change (∏ i, if bits x s i = bits x u i then (1 : F) else 0) *
    (∏ j, if bits y v j = bits y t j then 1 else 0) = _
  have delta (a : Wire) (b c : Val a) :
      (∏ i, if bits a b i = bits a c i then (1 : F) else 0) = if b = c then 1 else 0 := by
    by_cases h : b = c
    · simp [h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ((bits a).injective.ne h)
      rw [ite_eq_right h]
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp only [delta, eq_comm (a := v), ite_mul, one_mul, zero_mul, ite_and]

variable (G : Diagram F x y)

theorem eval_ident : ((ident F x y).attach G).eval = G.eval := by
  funext s t
  rw [Border.eval_attach]
  simp [weight_ident, ite_and, mul_ite]

theorem port_ident (i : slots x ⊕ slots y) : portEnd ((ident F x y).attach G) i = Sum.inr i := by
  cases i <;> rfl

variable [Fintype V] (o : G.V → V)

theorem port_coarsen (i : slots x ⊕ slots y) :
    portEnd (G.coarsen o) i = o (portEnd G i) := by cases i <;> rfl

theorem arity_coarsen (v : V) : (G.coarsen o).arity v ≤ push o (fun i => (G.arity i : ℝ)) v := by
  let f := fun i => (o (G.source i), o (G.target i))
  let e : (G.coarsen o).E ↪ G.E := Function.Embedding.subtype _
  have ha := site_arity (G.coarsen o) id v
  have h₁ : push id (fun i : (G.coarsen o).V => ((G.coarsen o).arity i : ℝ)) v =
      (G.coarsen o).arity v := by simp [push]
  rw [h₁] at ha
  rw [ha, site_arity]
  apply add_le_add
  · simp only [port_load, Function.id_comp]
    rw [show portEnd (G.coarsen o) = o ∘ portEnd G from funext (port_coarsen _ _)]
  · exact Nat.cast_le.mpr (degree_select f e v)

end Unification.OmegaNetworks.Compression.Rounds
end

/-!
# The mobile and immobile stations in a cell

Use `D` slots for mobile stations and one for the exterior identity.
Discard the scalar slots only after retaining their product.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Cells

open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g D T : ℕ} {L : ℝ}
variable {P : Board F x y h} (C : Cells P a g D T L) (bin : P.diagram.V → Fin D)

abbrev Slot := C.A × Option (Fin D)
abbrev before (P : Board F x y h) := (ident F x y).attach P.diagram

def pack (v : P.diagram.V) : C.A × Fin D := (C.cell v, bin v)

def seat : (before P).V → C.Slot
  | .inl v => (C.cell v, some (bin v))
  | .inr q => (C.cell (portEnd P.diagram q), none)

abbrev grouped := (before P).coarsen (C.seat bin)
abbrev stations := (C.grouped bin).prune

def place (v : (C.stations bin).V) := C.site v.val.1

theorem evaluation : ∃ c : F, ∀ x y,
    c * (C.stations bin).eval x y = P.diagram.eval x y := by
  obtain ⟨c, hc⟩ := (C.grouped bin).eval_prune
  refine ⟨c, fun x y => (hc _ _).trans ?_⟩
  rw [Diagram.eval_coarsen, eval_ident]

theorem port (q : slots x ⊕ slots y) :
    (portEnd (C.stations bin) q).val = (C.cell (portEnd P.diagram q), none) := by
  cases q <;> rfl

theorem loopless (e : (C.stations bin).E) :
    (C.stations bin).source e ≠ (C.stations bin).target e :=
  fun h => e.property (congrArg Subtype.val h)

theorem contact (e : (C.stations bin).E) :
    let p := C.place bin ((C.stations bin).source e)
    let q := C.place bin ((C.stations bin).target e)
    q.2 = p.2 ∧ (q.1 = p.1 ∨ q.1 ∈ C.adj p.1) := by
  rcases e with ⟨i|j|k, _⟩
  · exact ⟨(C.edge i).1, .inr (C.edge i).2⟩
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inl rfl⟩

def estimate (q : C.Slot) : ℝ :=
  q.2.elim (2 * exterior P.diagram C.cell q.1)
    (fun i => push (C.pack bin) P.charge (q.1, i))

omit [Field F] in
theorem estimate_nonneg (q : C.Slot) : 0 ≤ C.estimate bin q := by
  obtain ⟨c, _|i⟩ := q
  · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  · exact push_nonneg _ _ P.charge_nonneg _

theorem arity (v : (C.stations bin).V) : (C.stations bin).arity v ≤ C.estimate bin v.1 := by
  refine (arity_coarsen (before P) (C.seat bin) v.val).trans ?_
  unfold push
  rw [Fintype.sum_sum_type]
  obtain ⟨⟨c, _|i⟩, hv⟩ := v
  · simp only [seat, Prod.mk.injEq, reduceCtorEq, and_false, ite_false, sum_const_zero, zero_add,
      and_true]
    change _ ≤ 2 * (exterior P.diagram C.cell c : ℝ)
    rw [port_load, push, mul_sum]
    apply sum_le_sum
    intro q _
    change (if C.cell (portEnd P.diagram q) = c then (2 : ℝ) else 0) ≤ _
    simp [Function.comp_apply, mul_ite]
  · simp only [seat, Prod.mk.injEq, reduceCtorEq, and_false, ite_false, sum_const_zero, add_zero,
      Option.some.injEq]
    apply sum_le_sum
    intro v _
    simp only [pack, Prod.mk.injEq]
    split_ifs
    · exact P.cover v
    · exact le_rfl

omit [Field F] in
theorem exterior_le (c : C.A) : (exterior P.diagram C.cell c : ℝ) ≤ (D : ℝ) * T := calc
  _ ≤ push C.cell (fun v => (P.diagram.arity v : ℝ)) c := by
    rw [site_arity]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  _ ≤ push C.cell P.charge c := push_le_push _ P.cover _
  _ ≤ _ := C.mass c

omit [Field F] in
theorem cell_estimate (c : C.A) : (∑ i, C.estimate bin (c, i)) ≤ 3 * (D : ℝ) * T := by
  rw [Fintype.sum_option]
  change 2 * (exterior P.diagram C.cell c : ℝ) + (∑ i, push (C.pack bin) P.charge (c, i)) ≤ _
  rw [← push_fst, push_comp, show Prod.fst ∘ C.pack bin = C.cell from rfl]
  linarith [C.exterior_le c, C.mass c]

omit [Field F] in
theorem estimate_squares
    (bound : ∑ z, (push (C.pack bin) P.charge z) ^ 2 ≤ 3 * L * T)
    (exposed : ((wd x + wd y : ℕ) : ℝ) * D ≤ L) :
    (∑ z, (C.estimate bin z) ^ 2) ≤ 7 * L * T := by
  have he : (∑ c, (exterior P.diagram C.cell c : ℝ)) = wd x + wd y := by
    simp only [port_load, sum_push, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_sum, card_slots, Nat.cast_add]
  have he' : (∑ c, (2 * (exterior P.diagram C.cell c : ℝ)) ^ 2) ≤ 4 * L * T := calc
    _ ≤ ∑ c, 4 * ((D : ℝ) * T) * exterior P.diagram C.cell c := by
      apply sum_le_sum
      intro c _
      nlinarith only [mul_le_mul_of_nonneg_right (C.exterior_le c)
        (Nat.cast_nonneg (α := ℝ) (exterior P.diagram C.cell c))]
    _ ≤ _ := by
      rw [← mul_sum, he]
      rw [Nat.cast_add] at exposed
      linarith only [mul_le_mul_of_nonneg_right exposed (Nat.cast_nonneg (α := ℝ) T)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option]
  rw [sum_add_distrib]
  rw [Fintype.sum_prod_type] at bound
  exact (add_le_add he' bound).trans_eq (by ring)

end Unification.OmegaNetworks.Compression.Rounds.Cells
end

/-!
# Uniform width for the local input

A station can touch at most `D+1` slots in each of at most `g+1`
cells. Padding both orientations therefore adds at most `4T` to
its arity when `g < D` and `R D² ≤ T`.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Cells

open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g D T R : ℕ} {L : ℝ}
variable {P : Board F x y h} (C : Cells P a g D T L) (bin : P.diagram.V → Fin D)

theorem count_slots (s : Finset C.V) (i : Cell a) (p : (C.stations bin).V → Prop)
    [DecidablePred p]
    (hp : ∀ v, p v → (C.place bin v).1 ∈ s ∧ (C.place bin v).2 = i) :
    Fintype.card {v // p v} ≤ s.card * (D + 1) := by
  let f (v : {v // p v}) : s × Option (Fin D) :=
    (⟨(C.place bin v.1).1, (hp _ v.2).1⟩, v.1.val.2)
  have inj : Function.Injective f := by
    intro v w he
    have ha := congrArg (fun t : s × Option (Fin D) => t.1.val) he
    have hz := (hp _ v.2).2.trans (hp _ w.2).2.symm
    have hb := congrArg Prod.snd he
    exact Subtype.ext (Subtype.ext (Prod.ext (C.site.injective (Prod.ext ha hz)) hb))
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective f inj

omit [Field F] in
private theorem width_pos {G : Diagram F x y} {v w : G.V} (h : 0 < G.width v w) :
    ∃ e, G.source e = v ∧ G.target e = w := by
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp h
  exact ⟨e.1, e.2⟩

private theorem contacts (v : (C.stations bin).V) :
    Fintype.card {w // 0 < (C.stations bin).width v w ∨ 0 < (C.stations bin).width w v} ≤
      (g + 1) * (D + 1) := by
  let p := C.place bin v
  let s := insert p.1 (C.adj p.1)
  have hs : s.card ≤ g + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right (C.degree p.1) _)
  refine le_trans (C.count_slots bin s p.2 _ ?_) (Nat.mul_le_mul_right _ hs)
  intro w hw
  rw [show s = insert p.1 (C.adj p.1) from rfl, mem_insert]
  rcases hw with hw | hw
  · obtain ⟨e, hs, ht⟩ := width_pos hw
    have he := C.contact bin e
    rw [hs, ht] at he
    exact ⟨he.2, he.1⟩
  · obtain ⟨e, hs, ht⟩ := width_pos hw
    have he := C.contact bin e
    rw [hs, ht] at he
    exact ⟨he.2.imp Eq.symm (C.sym _ _), he.1.symm⟩

abbrev padded (R : ℕ) := (C.stations bin).pad R

theorem arity_padded (hg : g < D) (hR : R * D ^ 2 ≤ T) (v : (C.stations bin).V) :
    ((C.padded bin R).arity v : ℝ) ≤ C.estimate bin v.1 + 4 * T := by
  have hm : 2 * R * ((g + 1) * (D + 1)) ≤ 4 * T := calc
    _ ≤ 2 * R * (D * (2 * D)) := by gcongr <;> omega
    _ = 4 * (R * D ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hR
  have hx : (C.padded bin R).arity v ≤ (C.stations bin).arity v + 4 * T :=
    ((C.stations bin).arity_pad R v).trans (Nat.add_le_add_left
      ((Nat.mul_le_mul_left (2 * R) (C.contacts bin v)).trans hm) _)
  exact (Nat.cast_le.mpr hx).trans (by push_cast; exact add_le_add_left (C.arity bin v) _)

private theorem sum_slots (f : C.Slot → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∑ v : (C.stations bin).V, f v.1) ≤ ∑ z, f z := by
  let e : (C.stations bin).V ↪ C.Slot := Function.Embedding.subtype _
  change (∑ v : (C.stations bin).V, f (e v)) ≤ _
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hf z

theorem padded_mass (hg : g < D) (hR : R * D ^ 2 ≤ T) (p : C.V × Cell a) :
    push (C.place bin) (fun v => ((C.padded bin R).arity v : ℝ)) p ≤ 100 * (D : ℝ) * T := by
  let f (z : C.Slot) := if C.site z.1 = p then C.estimate bin z + 4 * T else 0
  have hf z : 0 ≤ f z := by
    have := C.estimate_nonneg bin z
    unfold f
    positivity
  refine le_trans ?_ ((C.sum_slots bin f hf).trans ?_)
  · apply sum_le_sum
    intro v _
    by_cases h : C.site v.1.1 = p
    · simpa only [f, place, h, ite_true] using C.arity_padded bin hg hR v
    · simp only [f, place, h, ite_false, le_refl]
  rw [Fintype.sum_prod_type]
  by_cases hp : ∃ c, C.site c = p
  · obtain ⟨c, rfl⟩ := hp
    rw [Fintype.sum_eq_single c]
    swap
    · intro b hb
      simp [f, hb]
    simp only [f, ite_true, sum_add_distrib, sum_const, card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have ht : (T : ℝ) ≤ D * T := le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show 1 ≤ D by omega))
    nlinarith only [ht, C.cell_estimate bin c, Nat.cast_nonneg (α := ℝ) T]
  · have hn c : C.site c ≠ p := fun he => hp ⟨c, he⟩
    simp only [f, hn, ite_false, sum_const_zero]
    positivity

theorem padded_squares (hg : g < D) (hR : R * D ^ 2 ≤ T)
    (budget : ∑ z, (C.estimate bin z) ^ 2 ≤ 7 * L * T) :
    (∑ v, ((C.padded bin R).arity v : ℝ) ^ 2) ≤ 10000 * L * T := by
  let f (z : C.Slot) := 2 * (C.estimate bin z) ^ 2 + 32 * (T : ℝ) ^ 2
  have hf z : 0 ≤ f z := by unfold f; positivity
  refine le_trans ?_ ((C.sum_slots bin f hf).trans ?_)
  · apply sum_le_sum
    intro v _
    have he := C.arity_padded bin hg hR v
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) he 2
    unfold f
    nlinarith only [this, sq_nonneg (C.estimate bin v.1 - 4 * T)]
  have hL : 0 ≤ L := by
    have hn : (0 : ℝ) ≤ (Fintype.card C.A : ℝ) * D * T := by positivity
    linarith [C.size]
  have count : Fintype.card C.Slot ≤ 2 * Fintype.card C.A * D := by
    simp only [Slot, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hcount : (Fintype.card C.Slot : ℝ) * T ≤ 34 * L := by
    have hx := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (Nat.cast_nonneg (α := ℝ) T)
    push_cast at hx
    linarith only [hx, C.size]
  have ht := mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg (α := ℝ) T)
  simp only [f, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  nlinarith only [budget, ht, mul_nonneg hL (Nat.cast_nonneg (α := ℝ) T)]

end Unification.OmegaNetworks.Compression.Rounds.Cells
end

/-! # The grouping step before local concentration -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds

open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g D T R : ℕ} {L θ : ℝ}

def Cells.input {P : Board F x y h} (C : Cells P a g D T L)
    (hg : g < D) (hR : 0 < R) (hr : R * D ^ 2 ≤ T)
    (hL : 0 ≤ L) (ext : ((wd x + wd y : ℕ) : ℝ) * D ≤ L) (b : P.diagram.V → Fin D)
    (hb' : ∑ z, (push (C.pack b) P.charge z) ^ 2 ≤ 3 * L * T) :
    Input F x y a D T R g (10000 * L) := by
  let G := C.stations b
  let p := C.place b
  let mobile (v : G.V) := v.val.2 ≠ none
  have present : (univ.image p).card ≤ Fintype.card C.A := by
    refine (card_le_card (t := univ.image C.site) ?_).trans card_image_le
    rintro z hz
    obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_univ v.val.1)
  have fixed : Fintype.card {v : G.V // ¬mobile v} ≤ Fintype.card C.A := by
    apply Fintype.card_le_of_injective (fun v : {v : G.V // ¬mobile v} => v.val.val.1)
    intro v w he
    exact Subtype.ext (Subtype.ext (Prod.ext he ((not_ne_iff.mp v.2).trans (not_ne_iff.mp w.2).symm)))
  have hsize (m : ℕ) (hm : m ≤ Fintype.card C.A) : (m : ℝ) * D * T ≤ 10000 * L := calc
    _ ≤ (Fintype.card C.A : ℝ) * D * T := by gcongr
    _ ≤ _ := C.size.trans (by linarith)
  exact {
    V := C.V
    diagram := G.pad R
    place := p
    adj := C.adj
    sym := C.sym
    degree := C.degree
    edge e := by
      obtain ⟨i, h₁, h₂⟩ := G.contact_pad R e
      rw [← h₁, ← h₂]
      exact C.contact b i
    loopless e := by
      obtain ⟨i, h₁, h₂⟩ := G.contact_pad R e
      rw [← h₁, ← h₂]
      exact C.loopless b i
    positive v := v.property.trans_le (G.arity_le_pad R v)
    width := G.divisible_pad hR
    mobile := mobile
    ext t := by
      have hv : portEnd (G.pad R) t = portEnd G t := by cases t <;> rfl
      unfold mobile
      rw [hv, C.port b]
      exact not_not.mpr rfl
    occupied := by exact_mod_cast hsize _ present
    immobile := by
      have hh := hsize _ fixed
      simp only [Fintype.card_eq_nat_card] at hh ⊢
      exact_mod_cast hh
    count m := by
      have hx := C.count_slots b {m.1} m.2 (fun v => C.place b v = m)
        (fun _ he => by rw [he]; simp)
      rw [card_singleton, one_mul] at hx
      exact hx.trans (by omega)
    mass := C.padded_mass b hg hr
    squares := C.padded_squares b hg hr (C.estimate_squares b hb' ext) }

private theorem Cells.prepare {P : Board F x y h} (C : Cells P a g D T L)
    (hg : g < D) (hR : 0 < R) (hr : R * D ^ 2 ≤ T)
    (sum : ∑ v, P.charge v ≤ L) (sq : ∑ v, P.charge v ^ 2 ≤ L * T)
    (ext : ((wd x + wd y : ℕ) : ℝ) * D ≤ L) :
    ∃ (Q : Input F x y a D T R g (10000 * L)) (c : F),
      (∀ i j, c * Q.diagram.eval i j = P.diagram.eval i j) ∧
      Fintype.card Q.V * 2 ^ a ≤ 2 * P.seats := by
  obtain ⟨b, hb⟩ := bins C.cell P.charge D T (by omega) P.charge_nonneg C.mass
  have hb' : ∑ z, (push (C.pack b) P.charge z) ^ 2 ≤ 3 * L * T := by
    refine hb.trans ?_
    linarith only [sq, mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α := ℝ) T)]
  let G := C.stations b
  let Q := C.input hg hR hr ((sum_nonneg fun v _ => P.charge_nonneg v).trans sum) ext b hb'
  obtain ⟨c, hc⟩ := C.evaluation b
  refine ⟨Q, c, fun i j => ?_, C.seats⟩
  change c * (G.pad R).eval i j = _
  rw [G.eval_pad]
  exact hc i j

/-- The first grouping step supplies the input to local concentration with
an absolute change in the total budget. -/
theorem prepare (P : Board F x y h) (hg : 0 < g) (hd : (4 * g) ^ 300 < D) (ht : 0 < T)
    (hR : 0 < R) (hr : R * D ^ 2 ≤ T) (ha : a < h) (ok : P.Ready g D T L θ)
    (slack : (P.seats : ℝ) * D * T ≤ L * (2 : ℝ) ^ (h - a)) (ext : ((wd x + wd y : ℕ) : ℝ) * D ≤ L) :
    ∃ (Q : Input F x y a D T R ((4 * g) ^ 300) (10000 * L)) (c : F),
      (∀ i j, c * Q.diagram.eval i j = P.diagram.eval i j) ∧
      Fintype.card Q.V * 2 ^ a ≤ 2 * P.seats := by
  obtain ⟨C⟩ := cells P hg (by omega) ht ha ok slack
  exact C.prepare hd hR hr ok.2.1 ok.2.2.1 ext

end Unification.OmegaNetworks.Compression.Rounds
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds

open Finset

def localDegree := (4 * 5 : ℕ) ^ 300

theorem localDegree_large : 8 ≤ localDegree := by
  unfold localDegree
  generalize he : 300 = n
  exact (by decide : 8 ≤ 4 * 5).trans (Nat.le_self_pow (by omega : n ≠ 0) _)

end Unification.OmegaNetworks.Compression.Rounds
end
