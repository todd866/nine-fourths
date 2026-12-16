-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardSharing
import Unification.OmegaNetworks.HardTravel

/-! # Placing a bit-encoded, degree-reduced network on a block host -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Fanout
open Finset Classical Packing

variable {F V : Type} [Field F] [Fintype V] {a b : Wire} {d h u : ℕ}
  {G : Bundled F a b} {T : Trie V d} (H : Fanout G T (Cell h))

def fixed (v : G.V) := T.frozen (H.site v).1

def exterior := (∀ i, H.fixed (G.left i)) ∧ (∀ i, H.fixed (G.right i))

abbrev freeze (he : H.exterior) : Freeze H.route.net.diagram where
  frozen j := T.fixed (H.place j).1
  exterior := by
    rintro (q|q)
    · exact he.1 q
    · exact he.2 q
  separate i := T.separate (H.edges i.1).2

abbrev frame (he : H.exterior) : (H.freeze he).Frame (Node V d) h where
  place := H.place
  frozen := T.fixed
  keep _ := Iff.rfl
  N := T.adj
  C := T.core
  ns _ _ := T.adj_symm
  cs _ _ := T.core_symm
  sub _ := filter_subset _ _
  group i := (H.edges i.1).1
  edge i := mem_filter.mpr ⟨(H.edges i.val.1).2, i.property⟩
  full i := (H.edges i.1).2

/-- The floor charge is paid once even for unused relay positions. -/
abbrev term (he : H.exterior) (hw : ∀ e, u ∣ G.width e) : Rounds.LocalTerm F a b h u where
  V := Node V d
  diagram := H.route.net.diagram
  freeze := H.freeze he
  frame := H.frame he
  one := H.injective
  width v w := H.route.net.divisible v w u (fun e _ _ => hw e.1)
  charge v := H.route.net.arity v + (u : ℝ)
  cover v := by rw [Bundled.arity_diagram]; exact le_add_of_nonneg_right (by positivity)
  floor v := le_add_of_nonneg_left (by positivity)

variable (he : H.exterior) (hw : ∀ e, u ∣ G.width e)

theorem eval_term : (H.term he hw).diagram.eval = G.eval := by
  rw [Bundled.eval_diagram, Routes.eval_net]

abbrev Frozen := {v // H.fixed v}
abbrev Mobile := {v // ¬ H.fixed v}

def fixedEquiv : H.Frozen ≃ (H.freeze he).Fixed where
  toFun v := ⟨.inl v.val, v.property⟩
  invFun
    | ⟨.inl v, hv⟩ => ⟨v, hv⟩
    | ⟨.inr _, hv⟩ => False.elim hv
  left_inv _ := rfl
  right_inv := by rintro ⟨v|v, hv⟩; rfl; exact False.elim hv

def coreEquiv : H.Mobile ⊕ Relay G.V d ≃ (H.freeze he).Core where
  toFun
    | .inl v => ⟨.inl v.val, v.property⟩
    | .inr v => ⟨.inr v, fun h => h⟩
  invFun
    | ⟨.inl v, hv⟩ => .inl ⟨v, hv⟩
    | ⟨.inr v, _⟩ => .inr v
  left_inv := by rintro (v | v) <;> rfl
  right_inv := by rintro ⟨v | v, _⟩ <;> rfl

theorem old_charge (v : G.V) : (H.term he hw).charge (.inl v) = G.arity v + (u : ℝ) := by
  change (H.route.net.arity (.inl v) : ℝ) + u = _
  rw [Routes.old_arity]

theorem core_max {B : ℝ} (hB : 0 ≤ B) (hcore : ∀ v : H.Mobile, G.arity v.val ≤ B)
    (hties : ∀ v w : H.Frozen, G.ties v.val w.val ≤ B) (v : (H.freeze he).Core) :
    (H.term he hw).charge v.val ≤ 2 * B + u := by
  obtain ⟨v|v, hv⟩ := v
  · rw [old_charge]
    have := hcore ⟨v, hv⟩
    change (G.arity v : ℝ) ≤ B at this
    linarith
  · have hh : (H.route.net.arity (.inr v) : ℝ) ≤ 2 * B := by
      by_cases h : H.fixed v.1
      · obtain ⟨w, hw⟩ := H.frozen_relay v h
        have hb : (G.ties v.1 w : ℝ) ≤ B := by
          by_cases ht : H.fixed w
          · exact hties ⟨v.1, h⟩ ⟨w, ht⟩
          · exact (Nat.cast_le.mpr (G.ties_le _ w)).trans (hcore ⟨w, ht⟩)
        exact (show (H.route.net.arity (.inr v) : ℝ) ≤ 2 * (G.ties v.1 w : ℝ) by exact_mod_cast hw).trans
          (by gcongr)
      · exact (show (H.route.net.arity (.inr v) : ℝ) ≤ 2 * (G.arity v.1 : ℝ) by
          exact_mod_cast H.relay_le v).trans (mul_le_mul_of_nonneg_left (hcore ⟨v.1, h⟩) (by norm_num))
    exact add_le_add_left hh _

theorem core_sum :
    (∑ v : (H.freeze he).Core, (H.term he hw).charge v.val) =
      (∑ v : H.Mobile, ((G.arity v.val : ℝ) + u)) +
        4 * (d + 1) * (∑ e, (G.width e : ℝ)) + Fintype.card (Relay G.V d) * (u : ℝ) := by
  rw [← (H.coreEquiv he).sum_comp, Fintype.sum_sum_type]
  change (∑ v : H.Mobile, (H.term he hw).charge (.inl v.val)) +
    (∑ v : Relay G.V d, ((H.route.net.arity (.inr v) : ℝ) + u)) = _
  have ht : (∑ v, (H.route.net.arity (.inr v) : ℝ)) = 4 * (d + 1) * (∑ e, (G.width e : ℝ)) := by
    exact_mod_cast H.total
  simp only [Routes.old_arity, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ht, add_assoc]

theorem frozen_sum (f : ℝ → ℝ) :
    (∑ v : (H.freeze he).Fixed, f ((H.term he hw).charge v.val)) =
      ∑ v : H.Frozen, f (G.arity v.val + (u : ℝ)) := by
  rw [← (H.fixedEquiv he).sum_comp]
  exact sum_congr rfl (fun v _ => congrArg f (old_charge H he hw v.val))

end Unification.OmegaNetworks.Sphere.Layout.Fanout
end

/-!
# Padding before routing

Round each bundle once. Routing afterwards preserves divisibility,
including when several bundles share a tree edge. The rounding cost is
bounded in terms of the number of incident bundles.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Classical Finset

variable {F V I : Type} {a b : Wire}

namespace Bundled
variable (G : Bundled F a b) (u : ℕ)

private def paddedCode (e : G.E) : G.state e ↪ (Fin (Diagram.padWidth u (G.width e)) → Bool) where
  toFun s i := if h : i.val < G.width e then G.code e s ⟨i.val, h⟩ else false
  inj' x y h := by
    apply (G.code e).injective
    funext i
    simpa using congrFun h (Fin.castLE (Diagram.le_padWidth u (G.width e)) i)

abbrev pad : Bundled F a b :=
  { G with width := fun e => Diagram.padWidth u (G.width e), code := G.paddedCode u }

theorem eval_pad [Field F] : (G.pad u).eval = G.eval := rfl

theorem divisible_pad (hu : 0 < u) (e : G.E) : u ∣ (G.pad u).width e :=
  Diagram.dvd_padWidth hu _

def degree (v : G.V) :=
  (∑ e, if G.src e = v then 1 else 0) + (∑ e, if G.dst e = v then 1 else 0)

private theorem round_le (p q : G.E → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ e, p e → q e) :
    (∑ e, if p e then Diagram.padWidth u (G.width e) else 0) ≤
      (∑ e, if p e then G.width e else 0) + u * ∑ e, if q e then 1 else 0 := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases he : p e
  · simpa [he, h e he] using Diagram.padWidth_le u (G.width e)
  · simp [he]

theorem arity_pad (v : G.V) : (G.pad u).arity v ≤ G.arity v + u * G.degree v := by
  have hs := G.round_le u (fun e => G.src e = v) _ (fun _ h => h)
  have ht := G.round_le u (fun e => G.dst e = v) _ (fun _ h => h)
  simp only [arity, pad, degree, mul_add]
  omega

theorem ties_pad (v w : G.V) : (G.pad u).ties v w ≤ G.ties v w + u * G.degree v := by
  have hs := G.round_le u (fun e => G.src e = v ∧ G.dst e = w) (fun e => G.src e = v)
    (fun _ h => h.1)
  have ht := G.round_le u (fun e => G.dst e = v ∧ G.src e = w) (fun e => G.dst e = v)
    (fun _ h => h.1)
  simp only [ties, pad, degree, mul_add]
  omega

theorem total_pad : ∑ e, (G.pad u).width e ≤ (∑ e, G.width e) + Fintype.card G.E * u := by
  simpa [sum_add_distrib] using sum_le_sum (fun e (_ : e ∈ univ) => Diagram.padWidth_le u (G.width e))

end Bundled

namespace Fanout
variable {G : Bundled F a b} {d : ℕ} {T : Trie V d}

abbrev pad (H : Fanout G T I) (u : ℕ) : Fanout (G.pad u) T I :=
  ⟨H.site, H.one, H.near, H.group⟩

variable [Field F] [Fintype V] {h u : ℕ} (H : Fanout G T (Packing.Cell h))

abbrev finish (he : H.exterior) (hu : 0 < u) : Rounds.LocalTerm F a b h u :=
  (H.pad u).term he (G.divisible_pad u hu)

theorem eval_finish (he : H.exterior) (hu : 0 < u) : (H.finish he hu).diagram.eval = G.eval :=
  ((H.pad u).eval_term he _).trans (G.eval_pad u)

end Fanout
end Unification.OmegaNetworks.Sphere.Layout
end

/-! Pre-routing estimates and the final common power of the scale. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Fanout
open Classical Finset Rounds Packing

variable {F V : Type} [Field F] [Fintype V] {a b : Wire} {c d h D T R g : ℕ} {W : ℝ}
  {G : Bundled F a b} {S : Trie V (c * d)} (H : Fanout G S (Cell h))

def exponent (c ℓ : ℕ) := 64 * (c + ℓ + 1) ^ 2

/-- All charges before routing and rounding. Only direct contacts between
frozen stations need a bound beyond the individual core arities. -/
structure Caps (P : Input F a b h D T R g W) (ℓ : ℕ) : Prop where
  cells : Fintype.card V ≤ D ^ c * Fintype.card P.V
  size : ((Fintype.card G.V : ℝ) + Fintype.card G.E) * T ≤ (D : ℝ) ^ c * W
  degree : ∀ v, G.degree v ≤ D ^ c
  frozenCount : (Fintype.card H.Frozen : ℝ) * D * T ≤ c * W
  frozenMax : ∀ v : H.Frozen, (G.arity v.val : ℝ) ≤ c * (D : ℝ) * T
  frozenSquare : (∑ v : H.Frozen, (G.arity v.val : ℝ) ^ 2) ≤ c * W * T
  coreMax : ∀ v : H.Mobile, (G.arity v.val : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 2)
  ties : ∀ v w : H.Frozen, (G.ties v.val w.val : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 2)
  coreSum : (∑ v : H.Mobile, (G.arity v.val : ℝ)) ≤ c * W * (1 + (d : ℝ))
  edges : (∑ e, (G.width e : ℝ)) ≤ c * W * (1 + (d : ℝ))

end Unification.OmegaNetworks.Sphere.Layout.Fanout
end

/-! # Counting incidences and bundle widths -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Bundled
open Classical Finset

variable {F V E : Type} {a b : Wire}

private theorem push_total [Fintype V] [Fintype E] (f : E → V) (w : E → ℕ) :
    (∑ v, ∑ e, if f e = v then w e else 0) = ∑ e, w e := by
  rw [sum_comm]
  simp

variable (G : Bundled F a b)

theorem degree_total : ∑ v, G.degree v = 2 * Fintype.card G.E := by
  unfold degree
  rw [sum_add_distrib, push_total, push_total]
  simp [two_mul]

theorem arity_total : ∑ v, G.arity v = wd a + wd b + 2 * ∑ e, G.width e := by
  unfold arity
  simp only [Fintype.card_subtype, card_filter, sum_add_distrib, push_total, sum_const, card_univ,
    card_slots, smul_eq_mul, mul_one]
  ring

/-- Counting the arities just at source hubs covers all wires. -/
theorem width_le_source [Fintype V] (f : V → G.V) (h : ∀ e, G.src e ∈ Set.range f) :
    ∑ e, G.width e ≤ ∑ v, G.arity (f v) := by
  choose j hj using h
  rw [← push_total j G.width]
  apply sum_le_sum
  intro v _
  calc
    _ ≤ ∑ e, if G.src e = f v then G.width e else 0 := by
      apply sum_le_sum
      intro e _
      by_cases he : j e = v
      · rw [← hj e, he, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right he]; exact Nat.zero_le _
    _ ≤ G.arity (f v) := by unfold arity; omega

theorem count_le_source [Fintype V] (f : V → G.V) (h : ∀ e, G.src e ∈ Set.range f) :
    Fintype.card G.E ≤ ∑ v, G.degree (f v) := by
  choose j hj using h
  rw [show Fintype.card G.E = ∑ _ : G.E, 1 by simp, ← push_total j (fun _ => 1)]
  apply sum_le_sum
  intro v _
  calc
    _ ≤ ∑ e, if G.src e = f v then 1 else 0 := by
      apply sum_le_sum
      intro e _
      by_cases he : j e = v
      · rw [← hj e, he, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right he]; exact Nat.zero_le _
    _ ≤ G.degree (f v) := Nat.le_add_right _ _

theorem sum_mobile (p : G.V → Prop) [DecidablePred p] (hl : ∀ i, ¬ p (G.left i))
    (hr : ∀ i, ¬ p (G.right i)) : ∑ v : {v // p v}, G.arity v.val ≤ 2 * ∑ e, G.width e := by
  let cost (v : G.V) := (∑ e, if G.src e = v then G.width e else 0) +
    (∑ e, if G.dst e = v then G.width e else 0)
  have he (v : {v // p v}) : G.arity v.val = cost v.val := by
    have h₁ (i) : G.left i ≠ v.val := fun h => hl i (h.symm ▸ v.property)
    have h₂ (i) : G.right i ≠ v.val := fun h => hr i (h.symm ▸ v.property)
    simp [arity, cost, h₁, h₂]
  simp_rw [he]
  calc
    _ = ∑ v ∈ univ.filter p, cost v := (sum_subtype _ (by simp) cost).symm
    _ ≤ ∑ v, cost v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [show (∑ v, cost v) = _ from sum_add_distrib, push_total, push_total, two_mul]

end Unification.OmegaNetworks.Sphere.Layout.Bundled
end

/-! # Loads of station legs and seams after splitting into chunks -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Finset Classical Packing Real

def proxy (M r e : ℕ) := 4 * sqrt ((M : ℝ) * r * e) + M

theorem proxy_nonneg (M r e : ℕ) : 0 ≤ proxy M r e := by unfold proxy; positivity

theorem chunk_le {M e : ℕ} (r : ℕ) (s : Chunk.Shape M e) (j : Fin M) :
    Chunk.width r (s.val j).val * sqrt M ≤ proxy M r e := by
  have h : (s.val j).val ≤ e := Nat.le_of_lt_succ (s.val j).isLt
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by have := j.isLt; omega)
  have hm : sqrt (M : ℝ) ≤ M := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  calc
    _ ≤ (4 * sqrt ((r : ℝ) * e) + 1) * sqrt M := by
      gcongr
      refine (Chunk.width_le _ _).trans ?_
      gcongr
    _ ≤ _ := by
      unfold proxy
      rw [mul_assoc (M : ℝ), sqrt_mul (by positivity : (0 : ℝ) ≤ M)]
      linarith

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  (C : V → Surface.Cell F (M * r) (M * t) T E X) (d : E → ℕ) {a b : Wire}

def seamWidth (_ : V → Surface.Cell F (M * r) (M * t) T E X) (d : E → ℕ) (e : E) :=
  proxy M r (d e)

def legWidth (i : Place C) := proxy M r (item C i).a + proxy M t (item C i).b

omit [Field F] [Fintype E] [Fintype V] in
theorem legWidth_nonneg (i : Place C) : 0 ≤ legWidth C i :=
  add_nonneg (proxy_nonneg ..) (proxy_nonneg ..)

namespace Backdrop

variable {C d} (B : Backdrop C a b) (p : Profile C d) (P : ℕ)

abbrev emitted := (B.emit p P p.widths).net

def chamberLoad (d : E → ℕ) (v : V) :=
  push B.src (seamWidth C d) v + push B.dst (seamWidth C d) v +
    push Sigma.fst (legWidth C) v

theorem chamberA (v : V) (j : Fin M) :
    (B.emitted p P).arity (.inr (.inl (v, j))) =
      (∑ e, if B.src e = v then p.widths.seam (e, j) else 0) +
      (∑ e, if B.dst e = v then p.widths.seam (e, j) else 0) +
      ∑ i, if i.1 = v then p.widths.leg (.inl (i, j)) else 0 := by
  rw [Attach.right_arity]
  simp [Bundled.arity, chambers, seamEnd, socket, Grid.map, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and]

theorem chamberB (v : V) (j : Fin M) :
    (B.emitted p P).arity (.inr (.inr (v, j))) =
      ∑ i, if i.1 = v then p.widths.leg (.inr (i, j)) else 0 := by
  rw [Attach.right_arity]
  simp [Bundled.arity, chambers, seamEnd, socket, Grid.map, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and]

theorem station (v : B.base.V) :
    (B.emitted p P).arity (.inl v) = B.base.arity v +
      ∑ i, if B.owner i = v then
        (∑ j, p.widths.leg (.inl (i, j))) + (∑ j, p.widths.leg (.inr (i, j))) else 0 := by
  rw [Attach.left_arity]
  simp only [arm, Grid.point, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
  rw [← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : B.owner i = v <;> simp [h]

private theorem push_est {Y Z : Type} [Fintype Y] (loc : Y → Z) (v : Z) (w : Y → ℕ)
    (cost : Y → ℝ) (x : ℝ) (hw : ∀ i, w i * x ≤ cost i) :
    (∑ i, if loc i = v then w i else 0 : ℕ) * x ≤ push loc cost v := by
  rw [Nat.cast_sum, sum_mul]
  apply sum_le_sum
  intro i _
  by_cases h : loc i = v <;> simp [h, hw i]

theorem station_le (v : B.base.V) : ((B.emitted p P).arity (.inl v) : ℝ) ≤
    B.base.arity v + push B.owner (legWidth C) v := by
  rw [station, Nat.cast_add]
  gcongr
  rw [← mul_one (↑(∑ i, if B.owner i = v then
    (∑ j, p.widths.leg (.inl (i, j))) + (∑ j, p.widths.leg (.inr (i, j))) else 0) : ℝ)]
  apply push_est
  intro i
  rw [mul_one, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  exact add_le_add (Chunk.total_width r (p.1 (.inr i))) (Chunk.total_width t (p.2 i))

theorem chamber_le (s : Grid M V) :
    (B.emitted p P).arity (.inr s) * sqrt M ≤ B.chamberLoad d (Grid.point s) := by
  have h (v : V) (j : Fin M) (f : E → V) :=
    push_est f v (fun e => p.widths.seam (e, j)) (seamWidth C d) (sqrt M)
      (fun e => chunk_le r (p.1 (.inl e)) j)
  rcases s with ⟨v, j⟩ | ⟨v, j⟩
  · rw [chamberA, Nat.cast_add, Nat.cast_add, add_mul, add_mul]
    refine add_le_add (add_le_add (h v j B.src) (h v j B.dst)) ?_
    apply push_est
    intro i
    exact (chunk_le r (p.1 (.inr i)) j).trans (le_add_of_nonneg_right (proxy_nonneg ..))
  · rw [chamberB]
    have hn (f : E → V) := push_nonneg f (seamWidth C d) (fun _ => proxy_nonneg ..) v
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (hn B.src) (hn B.dst)))
    apply push_est
    intro i
    exact (chunk_le t (p.2 i) j).trans (le_add_of_nonneg_left (proxy_nonneg ..))

theorem emitted_width :
    (∑ e, ((B.emitted p P).width e : ℝ)) ≤
      (∑ e, (B.base.width e : ℝ)) + (∑ e, seamWidth C d e) + ∑ i, legWidth C i := by
  simp only [emitted, Attach.net, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type]
  rw [← sum_add_distrib, ← add_assoc]
  refine add_le_add (add_le_add le_rfl (sum_le_sum ?_)) (sum_le_sum ?_)
  · exact fun e _ => Chunk.total_width r (p.1 (.inl e))
  · exact fun i _ => add_le_add (Chunk.total_width r (p.1 (.inr i))) (Chunk.total_width t (p.2 i))

theorem emitted_total : (∑ v, ((B.emitted p P).arity v : ℝ)) ≤
    (∑ v, (B.base.arity v : ℝ)) + 2 * ((∑ e, seamWidth C d e) + ∑ i, legWidth C i) := by
  rw [← Nat.cast_sum, ← Nat.cast_sum, Bundled.arity_total, Bundled.arity_total]
  push_cast
  linarith only [B.emitted_width p P]

end Backdrop
end Unification.OmegaNetworks.Sphere.Layout
end

/-!
# Host slots for a sphere expansion

Within each occupied cell reserve slots for stations of either status,
two ordinary hubs, and the two forms in each chunk. The larger host is
independent of the profile or the active station list.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Sharing
open Classical Finset Packing Rounds

variable {F U X E V K : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y) {h D T R g : ℕ} {W : ℝ} (P : Input F a b h D T R g W)

/-- Shared across the independent block occurrences of a host. -/
structure Steering {V : Type} (adj : V → Finset V) (n : ℕ) where
  rank : V → V → Fin (n + 1)
  inject : ∀ v, Set.InjOn (rank v) (insert v (adj v) : Finset V)

def Steering.any {V : Type} (adj : V → Finset V) (n : ℕ) (h : ∀ v, (adj v).card ≤ n) :
    Steering adj n := by
  let f (v : V) : ↥(insert v (adj v)) ↪ Fin (n + 1) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact (card_insert_le ..).trans (Nat.add_le_add_right (h v) 1)))
  refine ⟨fun v w => if h : w ∈ insert v (adj v) then f v ⟨w, h⟩ else 0, ?_⟩
  intro v x hx y hy he
  change x ∈ insert v (adj v) at hx
  change y ∈ insert v (adj v) at hy
  simp only [dite_eq_left hx, dite_eq_left hy] at he
  exact congrArg Subtype.val ((f v).injective he)

/-- The seam contacts respect the input blocks. -/
structure Geo (k : ℕ) where
  site : V ↪ P.V × Cell h
  near : ∀ e, let p := site (S.src e); let q := site (S.dst e)
    p.2 = q.2 ∧ (q.1 = p.1 ∨ q.1 ∈ P.adj p.1)
  count : ∀ v, (C v).stations.length ≤ D ^ k
  chunks : M ≤ D ^ k
  degree : g ≤ D ^ k
  frozen : Place C → Prop
  left : ∀ i, frozen (S.left i)
  right : ∀ i, frozen (S.right i)
  steer : Steering P.adj (D ^ k) := Steering.any _ _ (fun i => (P.degree i).trans degree)

abbrev Position := S.Vertex ⊕ Grid M V

def home : S.Position → V
  | .inl (.inl i) => i.1
  | .inl (.inr (.inl v)) | .inl (.inr (.inr v)) => v
  | .inr s => Grid.point s

abbrev Slot (M D k : ℕ) := (Bool × Fin (D ^ k)) ⊕ (Bool ⊕ (Fin M ⊕ Fin M))

def frozenSlot {M D k : ℕ} : Slot M D k → Prop
  | .inl i => i.1 = true
  | .inr _ => False

def radius (k : ℕ) := 8 * (k + 1)

namespace Geo

variable {S P} {k : ℕ} (G : S.Geo P k)

def slot : S.Position → Slot M D k
  | .inl (.inl i) => .inl (decide (G.frozen i), Fin.castLE (G.count i.1) i.2)
  | .inl (.inr (.inl _)) => .inr (.inl false)
  | .inl (.inr (.inr _)) => .inr (.inl true)
  | .inr (.inl p) => .inr (.inr (.inl p.2))
  | .inr (.inr p) => .inr (.inr (.inr p.2))

def place (x : S.Position) : (P.V × Slot M D k) × Cell h :=
  (((G.site (S.home x)).1, G.slot x), (G.site (S.home x)).2)

theorem one : Function.Injective G.place := by
  intro x y h
  have he : S.home x = S.home y := G.site.injective (congrArg (fun p => (p.1.1, p.2)) h)
  have hf : G.slot x = G.slot y := congrArg (fun p => p.1.2) h
  rcases x with ((⟨v, i⟩ | v | v) | (⟨v, i⟩ | ⟨v, i⟩)) <;>
    rcases y with ((⟨u, j⟩ | u | u) | (⟨u, j⟩ | ⟨u, j⟩))
  all_goals simp only [slot, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hf
  all_goals change v = u at he
  all_goals subst u
  · have : i = j := Fin.ext (congrArg (fun x : Fin (D ^ k) => x.val) hf.2)
    rw [this]
  · rfl
  · rfl
  · rw [hf]
  · rw [hf]

def neighbors (_ : S.Geo P k) (p : P.V × Slot M D k) :=
  insert p.1 (P.adj p.1) ×ˢ (univ : Finset (Slot M D k))

theorem symmetric (x y : P.V × Slot M D k) (h : x ∈ G.neighbors y) : y ∈ G.neighbors x := by
  simp only [neighbors, mem_product, mem_univ, and_true, mem_insert] at h ⊢
  exact h.imp Eq.symm (P.sym _ _)

include G in
theorem slot_count (hD : 4 ≤ D) : Fintype.card (Slot M D k) ≤ 6 * D ^ k := by
  simp only [Slot, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  have := G.chunks
  have : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  omega

theorem polynomial (hD : 4 ≤ D) (k : ℕ) : 64 * (D ^ k) ^ 3 ≤ D ^ radius k := by
  calc
    _ ≤ D ^ 3 * (D ^ k) ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD 3)
    _ = D ^ (3 + k * 3) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold radius; omega)

include G in
theorem host_count (hD : 4 ≤ D) :
    Fintype.card (P.V × Slot M D k) ≤ D ^ radius k * Fintype.card P.V := by
  rw [Fintype.card_prod, mul_comm]
  apply Nat.mul_le_mul_right
  exact ((G.slot_count hD).trans (Nat.mul_le_mul (by decide : 6 ≤ 64) (Nat.le_self_pow (by decide : 3 ≠ 0) _))).trans
    (polynomial hD k)

theorem neighbor_count (hD : 4 ≤ D) (v : P.V × Slot M D k) :
    (G.neighbors v).card ≤ D ^ radius k := by
  rw [neighbors, card_product, card_univ]
  have h₁ := (card_insert_le v.1 (P.adj v.1)).trans (Nat.add_le_add_right ((P.degree _).trans G.degree) 1)
  have hp : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (D ^ k + 1) * (6 * D ^ k) := Nat.mul_le_mul h₁ (G.slot_count hD)
    _ ≤ 64 * (D ^ k) ^ 3 := by nlinarith [Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)]
    _ ≤ _ := polynomial hD k

variable {d : ℕ} (hD : D = 2 ^ d) (hD' : 4 ≤ D)

def steeringCode (hc : M ≤ D ^ k) : Fin (D ^ k + 1) × Slot M D k ↪ Address (radius k * d) := by
  apply binaryCode
  simp only [Slot, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  rw [mul_comm (radius k), pow_mul, ←hD]
  have hp : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (D ^ k + 1) * (6 * D ^ k) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 64 * (D ^ k) ^ 3 := by nlinarith [Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)]
    _ ≤ _ := polynomial hD' k

abbrev tree : Trie (P.V × Slot M D k) (radius k * d) where
  near := G.neighbors
  symm := G.symmetric
  frozen v := frozenSlot v.2
  code v w := steeringCode hD hD' G.chunks (G.steer.rank v.1 w.1, w.2)
  inject v x hx y hy he := by
    obtain ⟨he, hs⟩ := Prod.mk.inj ((steeringCode hD hD' G.chunks).injective he)
    exact Prod.ext (G.steer.inject _ (mem_product.mp hx).1 (mem_product.mp hy).1 he) hs

variable [Field F] [Fintype E] [Fintype V] [Fintype K] {e : E → ℕ} (p : Profile C e) (L : ℕ)

private theorem contacts (i : (S.backdrop.emitted p L).E) :
    let s := G.place ((S.backdrop.emitted p L).src i)
    let t := G.place ((S.backdrop.emitted p L).dst i)
    s.2 = t.2 ∧ (t.1.1 = s.1.1 ∨ t.1.1 ∈ P.adj s.1.1) := by
  rcases i with ⟨i, j|j|j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · exact ⟨rfl, .inl rfl⟩
  · exact G.near j.val
  · exact ⟨rfl, .inl rfl⟩
  · exact G.near i
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inl rfl⟩

abbrev layout : Fanout (S.backdrop.emitted p L) (G.tree hD hD') (Cell h) where
  site := G.place
  one := G.one
  group i := (G.contacts p L i).1
  near i := mem_product.mpr ⟨mem_insert.mpr (G.contacts p L i).2, mem_univ _⟩

theorem fixed_item (i : Place C) :
    (G.layout hD hD' p L).fixed (.inl (.inl i)) ↔ G.frozen i := by
  change decide (G.frozen i) = true ↔ _
  simp

theorem external : (G.layout hD hD' p L).exterior :=
  ⟨fun i => (G.fixed_item hD hD' p L _).mpr (G.left i),
    fun i => (G.fixed_item hD hD' p L _).mpr (G.right i)⟩

def frozenEquiv : {i // G.frozen i} ≃ (G.layout hD hD' p L).Frozen where
  toFun i := ⟨.inl (.inl i.val), (G.fixed_item hD hD' p L _).mpr i.property⟩
  invFun
    | ⟨.inl (.inl i), hi⟩ => ⟨i, (G.fixed_item hD hD' p L _).mp hi⟩
    | ⟨.inl (.inr (.inl _)), hi⟩ | ⟨.inl (.inr (.inr _)), hi⟩
    | ⟨.inr (.inl _), hi⟩ | ⟨.inr (.inr _), hi⟩ => False.elim hi
  left_inv _ := rfl
  right_inv := by
    rintro ⟨((i | v | v) | (v|v)), hi⟩
    · rfl
    all_goals exact False.elim hi

end Geo
end Unification.OmegaNetworks.Sphere.Layout.Sharing
end

section
/-! # Scale inequalities for the common routing host -/

namespace Unification.OmegaNetworks.Sphere.Layout.Fanout
open Finset

variable {c d D T u ℓ C : ℕ}

theorem exponent_bounds (hC : exponent c ℓ ≤ C) :
    3 * c + ℓ + 2 ≤ C ∧ 8 * (c + 1) ^ 2 ≤ C := by
  unfold exponent at hC
  constructor <;> nlinarith [Nat.zero_le (c * ℓ)]

theorem host_bound (hD : D = 2 ^ d) (hD' : 4 ≤ D) (hC : exponent c ℓ ≤ C) :
    (1 + (c * d + 1) * 2 ^ (c * d)) * D ^ c ≤ D ^ C ∧ (c * d + 1) * 2 ^ (c * d) ≤ (D ^ c) ^ 2 ∧
      max 3 (2 ^ (c * d)) ≤ D ^ C := by
  have hc := (exponent_bounds hC).1
  have he : 2 ^ (c * d) = D ^ c := by rw [hD, ← pow_mul, mul_comm c]
  have hp : 1 ≤ D ^ c := Nat.one_le_pow _ _ (by omega)
  have hq : c * d + 1 ≤ D ^ c := by rw [← he]; exact Nat.lt_two_pow_self
  have hr : (c * d + 1) * 2 ^ (c * d) ≤ (D ^ c) ^ 2 := by rw [he, pow_two]; gcongr
  have h := Nat.pow_le_pow_right (by omega : 0 < D) (show 3 * c + 1 ≤ C by omega)
  refine ⟨?_, hr, max_le ?_ ?_⟩
  · refine le_trans ?_ h
    rw [pow_succ, mul_comm 3 c, pow_mul D c 3]
    calc
      _ ≤ (1 + (D ^ c) ^ 2) * D ^ c := by gcongr
      _ ≤ (D ^ c) ^ 3 * 2 := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (D ^ c)]
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · exact (show 3 ≤ D by omega).trans (Nat.le_self_pow (by omega) _)
  · rw [he]
    exact Nat.pow_le_pow_right (by omega) (by omega)

theorem padding_budget (hD : 4 ≤ D) (hC : exponent c ℓ ≤ C) (hs : u * D ^ C ≤ T) :
    (u : ℝ) * ((D : ℝ) ^ c) ^ 3 ≤ T ∧
      ((u : ℝ) * ((D : ℝ) ^ c + 1)) * (4 * (D : ℝ) ^ ℓ) ≤ T := by
  have hc := (exponent_bounds hC).1
  have hp : 1 ≤ D ^ c := Nat.one_le_pow _ _ (by omega)
  have hb (n) (hn : n ≤ C) : u * D ^ n ≤ T :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hn)).trans hs
  have h₁ := hb (c * 3) (by omega)
  rw [pow_mul] at h₁
  have h₂ : u * (D ^ c + 1) * (4 * D ^ ℓ) ≤ T := calc
    _ ≤ u * (D ^ c * 2) * (4 * D ^ ℓ) := by gcongr; omega
    _ = u * D ^ c * D ^ ℓ * 8 := by ring
    _ ≤ u * D ^ c * D ^ ℓ * D ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = u * D ^ (c + ℓ + 2) := by simp [pow_add, mul_assoc]
    _ ≤ T := hb _ (by omega)
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

end Unification.OmegaNetworks.Sphere.Layout.Fanout
end

/-!
# Concentration after binary routing

The square budget covers frozen charges. A logarithmic routing depth
multiplies the total core width; rounding every bundle and charging
unused slots consume only the allowed polynomial padding margin.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Fanout
open Classical Finset Rounds Packing

variable {F V : Type} [Field F] [Fintype V] {a b : Wire} {c d h D T R g u C ℓ : ℕ} {W : ℝ}
  {G : Bundled F a b} {S : Trie V (c * d)} (H : Fanout G S (Cell h))
  (P : Input F a b h D T R g W)

omit [Field F] in
private theorem charge_pad (h : H.Caps P ℓ) (u : ℕ) (v : G.V) :
    ((G.pad u).arity v : ℝ) + u ≤ G.arity v + (u : ℝ) * ((D : ℝ) ^ c + 1) := by
  have hh : (G.pad u).arity v ≤ G.arity v + u * D ^ c :=
    (G.arity_pad u v).trans (by gcongr; exact h.degree v)
  have ht : ((G.pad u).arity v : ℝ) ≤ G.arity v + u * (D : ℝ) ^ c := by exact_mod_cast hh
  linarith

omit [Field F] in
private theorem size_pad (h : H.Caps P ℓ) (hD : 4 ≤ D) (hC : exponent c ℓ ≤ C)
    (hs : u * D ^ C ≤ T) :
    ((Fintype.card G.V : ℝ) + Fintype.card G.E) * u * ((D : ℝ) ^ c) ^ 2 ≤ W := by
  have hp : 0 < (D : ℝ) ^ c := by positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ = ((Fintype.card G.V : ℝ) + Fintype.card G.E) * (u * ((D : ℝ) ^ c) ^ 3) := by ring
    _ ≤ ((Fintype.card G.V : ℝ) + Fintype.card G.E) * T := by
      gcongr
      exact (padding_budget hD hC hs).1
    _ ≤ _ := h.size.trans_eq (mul_comm _ _)

private theorem sum_finish (hcap : H.Caps P ℓ) (hD : D = 2 ^ d) (hD' : 4 ≤ D) (hc : 1 ≤ c)
    (hC : exponent c ℓ ≤ C) (hu : 0 < u) (hs : u * D ^ C ≤ T) (he : H.exterior) :
    (∑ v : (H.finish he hu).freeze.Core, (H.finish he hu).charge v.val) ≤ C * W * (1 + (d : ℝ)) ^ 2 := by
  let p := (D : ℝ) ^ c
  have hp : 1 ≤ p := one_le_pow₀ (by exact_mod_cast (show 1 ≤ D by omega))
  have ht := H.size_pad P hcap hD' hC hs
  have hW : 0 ≤ W := le_trans (by positivity) ht
  have hv : (Fintype.card G.V : ℝ) * u * p ^ 2 ≤ W := le_trans (by gcongr; simp) ht
  have hj : (Fintype.card G.E : ℝ) * u ≤ W := calc
    _ ≤ (Fintype.card G.E : ℝ) * u * p ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp)
    _ ≤ _ := le_trans (by gcongr; simp) ht
  have hrelay : (Fintype.card (Relay G.V (c * d)) : ℝ) * u ≤ W := by
    have hh : Fintype.card (Relay G.V (c * d)) ≤ Fintype.card G.V * (D ^ c) ^ 2 := by
      simp only [Relay, Address, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      exact Nat.mul_le_mul_left _ (host_bound hD hD' hC).2.1
    calc
      _ ≤ (Fintype.card G.V : ℝ) * p ^ 2 * u := by gcongr; unfold p; exact_mod_cast hh
      _ = (Fintype.card G.V : ℝ) * u * p ^ 2 := by ring
      _ ≤ _ := hv
  have hold : (∑ v : H.Mobile, (((G.pad u).arity v.val : ℝ) + u)) ≤
      c * W * (1 + (d : ℝ)) + 2 * W := by
    have hb : (Fintype.card H.Mobile : ℝ) ≤ Fintype.card G.V :=
      Nat.cast_le.mpr (Fintype.card_subtype_le _)
    calc
      _ ≤ ∑ v : H.Mobile, ((G.arity v.val : ℝ) + u * (p + 1)) :=
        sum_le_sum fun v _ => H.charge_pad P hcap u v.val
      _ = (∑ v : H.Mobile, (G.arity v.val : ℝ)) + Fintype.card H.Mobile * (u * (p + 1)) := by
        simp [sum_add_distrib]
      _ ≤ c * W * (1 + (d : ℝ)) + Fintype.card G.V * (u * (2 * p ^ 2)) := by
        gcongr
        · exact hcap.coreSum
        · nlinarith only [hp]
      _ ≤ _ := by linarith only [hv]
  have hsum : (∑ e, ((G.pad u).width e : ℝ)) ≤ c * W * (1 + (d : ℝ)) + W := by
    have hb := G.total_pad u
    have hh : (∑ e, ((G.pad u).width e : ℝ)) ≤ (∑ e, (G.width e : ℝ)) + Fintype.card G.E * (u : ℝ) := by
      exact_mod_cast hb
    exact hh.trans (add_le_add hcap.edges hj)
  have hh := (H.pad u).core_sum he (G.divisible_pad u hu)
  refine hh.trans_le ?_
  push_cast
  calc
    _ ≤ (c * W * (1 + (d : ℝ)) + 2 * W) + 4 * (c * d + 1) * (c * W * (1 + d) + W) + W := by
      exact add_le_add (add_le_add hold (mul_le_mul_of_nonneg_left hsum (by positivity))) hrelay
    _ ≤ 8 * ((c : ℝ) + 1) ^ 2 * W * (1 + d) ^ 2 := by
      apply sub_nonneg.mp
      ring_nf
      positivity
    _ ≤ _ := by gcongr; exact_mod_cast (exponent_bounds hC).2

private theorem max_finish (hcap : H.Caps P ℓ) (hD : 4 ≤ D)
    (hC : exponent c ℓ ≤ C) (hu : 0 < u) (hs : u * D ^ C ≤ T) (he : H.exterior)
    (v : (H.finish he hu).freeze.Core) :
    (H.finish he hu).charge v.val * (D : ℝ) ^ ℓ ≤ T := by
  let B := (T : ℝ) / (D : ℝ) ^ (ℓ + 2)
  let p := (D : ℝ) ^ c
  have hh := (H.pad u).core_max he (G.divisible_pad u hu) (B := B + u * p)
    (by unfold B p; positivity) (by
      intro w
      exact (show ((G.pad u).arity w.val : ℝ) ≤ G.arity w.val + (u : ℝ) * p by
        have := H.charge_pad P hcap u w.val
        unfold p; linarith).trans (add_le_add_left (hcap.coreMax w) _)) (by
      intro w w'
      have h₁ := (G.ties_pad u w.val w'.val).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left u (hcap.degree w.val)) _)
      exact (show ((G.pad u).ties w.val w'.val : ℝ) ≤ G.ties w.val w'.val + (u : ℝ) * p by
        unfold p; exact_mod_cast h₁).trans (add_le_add_left (hcap.ties w w') _)) v
  have hD' : 4 ≤ (D : ℝ) := by exact_mod_cast hD
  have h₁ : B * (D : ℝ) ^ ℓ ≤ T / 4 := by
    have h : B * (D : ℝ) ^ ℓ = T / (D : ℝ) ^ 2 := by
      unfold B
      rw [pow_add]
      field_simp
    rw [h]
    gcongr
    nlinarith
  have h₂ : (u : ℝ) * (p + 1) * (4 * (D : ℝ) ^ ℓ) ≤ T := (padding_budget hD hC hs).2
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  linarith only [h₁, h₂, show 0 ≤ (u : ℝ) * (D : ℝ) ^ ℓ by positivity]

theorem concentrated (hD : D = 2 ^ d) (hD' : 4 ≤ D) (hc : 1 ≤ c) (hC : exponent c ℓ ≤ C)
    (hu : 0 < u) (hs : u * D ^ C ≤ T) (he : H.exterior) (hcap : H.Caps P ℓ) :
    Concentrated P (H.finish he hu) C d ℓ := by
  have hC₄ : 4 * c ≤ C := by have := (exponent_bounds hC).2; nlinarith
  have hCc : c ≤ C := by omega
  have hW : 0 ≤ W := le_trans (by positivity) (H.size_pad P hcap hD' hC hs)
  have hscale : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hp : (u : ℝ) * ((D : ℝ) ^ c + 1) ≤ T := by
    refine (le_mul_of_one_le_right (by positivity) ?_).trans (padding_budget hD' hC hs).2
    have : 1 ≤ (D : ℝ) ^ ℓ := one_le_pow₀ hscale
    linarith
  have charge (v : G.V) : ((G.pad u).arity v : ℝ) + u ≤ G.arity v + (T : ℝ) :=
    (H.charge_pad P hcap u v).trans (add_le_add_right hp _)
  have host := host_bound hD hD' hC
  let H' := H.pad u
  have hw := G.divisible_pad u hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, H.max_finish P hcap hD' hC hu hs he,
    H.sum_finish P hcap hD hD' hc hC hu hs he⟩
  · change Fintype.card (Node V (c * d)) ≤ _
    rw [node_count]
    calc
      _ ≤ (1 + (c * d + 1) * 2 ^ (c * d)) * (D ^ c * Fintype.card P.V) := Nat.mul_le_mul_left _ hcap.cells
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ host.1
  · intro v
    exact (S.core_degree v).trans (by omega)
  · intro v
    exact (S.degree v).trans host.2.2
  · rw [← Fintype.card_congr (H'.fixedEquiv he)]
    exact hcap.frozenCount.trans (by gcongr)
  · intro v
    obtain ⟨w, rfl⟩ := (H'.fixedEquiv he).surjective v
    change (H'.term he hw).charge (.inl w.val) ≤ _
    rw [H'.old_charge he hw]
    calc
      _ ≤ G.arity w.val + (T : ℝ) := charge w.val
      _ ≤ (c : ℝ) * D * T + D * T := add_le_add (hcap.frozenMax w)
        (le_mul_of_one_le_left (by positivity) hscale)
      _ = ((c : ℝ) + 1) * D * T := by ring
      _ ≤ _ := by gcongr; exact_mod_cast (show c + 1 ≤ C by omega)
  · refine (H'.frozen_sum he hw (fun t => t ^ 2)).trans_le ?_
    have hsum : (Fintype.card H.Frozen : ℝ) * T ≤ c * W := calc
      _ ≤ Fintype.card H.Frozen * (D : ℝ) * T := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hscale
      _ ≤ _ := hcap.frozenCount
    calc
      _ ≤ ∑ v : H.Frozen, (2 * (G.arity v.val : ℝ) ^ 2 + 2 * (T : ℝ) ^ 2) := by
        apply sum_le_sum
        intro v _
        have hb := pow_le_pow_left₀ (by positivity) (charge v.val) 2
        nlinarith only [hb, sq_nonneg ((G.arity v.val : ℝ) - T)]
      _ = 2 * (∑ v : H.Frozen, (G.arity v.val : ℝ) ^ 2) + 2 * (Fintype.card H.Frozen * T) * T := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        ring
      _ ≤ 4 * (c : ℝ) * W * T := by
        linarith only [hcap.frozenSquare, mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg T)]
      _ ≤ _ := by gcongr; exact_mod_cast hC₄

end Unification.OmegaNetworks.Sphere.Layout.Fanout
end

/-! # Width and incident bundle counts for ordinary keys -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Sharing
open Finset
open scoped Classical

variable {K : Type} [Fintype K]

private theorem by_key {A : Type} [Fintype A] (p : K → A → Prop) [∀ k, DecidablePred (p k)]
    (keys : A → Finset K) (he : ∀ k i, p k i ↔ k ∈ keys i) (f : K → ℕ) (g : A → ℕ) :
    (∑ k, ∑ i : {a // p k a}, g i.val * f k) = ∑ i, g i * (∑ k ∈ keys i, f k) := by
  have row k : (∑ i : {a // p k a}, g i.val * f k) =
      ∑ i, if k ∈ keys i then g i * f k else 0 := by
    rw [← sum_subtype (univ.filter (p k)) (fun _ => mem_filter_univ _) (fun i => g i * f k),
      sum_filter]
    simp only [he]
  simp_rw [row]
  rw [sum_comm]
  simp [mul_sum]

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y)

private def traffic (f : K → ℕ) (v : S.Vertex) :=
  ∑ e : S.Edge, Packing.arityCost v (S.source e, S.target e) * f e.1

omit [Field F] in
private theorem expanded (f : K → ℕ) (v : S.Vertex) :
    S.traffic f v =
      (∑ a, Packing.arityCost v (.inr (.inl a), .inr (.inr a)) * (∑ k ∈ S.seen a, f k)) +
      (∑ e, Packing.arityCost v (.inr (.inl (S.src e)), .inr (.inl (S.dst e))) *
        (∑ k ∈ S.seen (S.src e) ∩ S.seen (S.dst e), f k)) +
      (∑ i : Place C, Packing.arityCost v (.inr (.inl i.1), .inl i) * (∑ k ∈ S.reads i, f k)) := by
  rw [traffic, Fintype.sum_sigma]
  simp only [Fintype.sum_sum_type, source, start, target, sum_add_distrib,
    ← add_assoc]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
  · exact by_key (fun k a => k ∈ S.seen a) S.seen (fun _ _ => Iff.rfl) f
      (fun a => Packing.arityCost v (.inr (.inl a), .inr (.inr a)))
  · exact by_key (fun k e => k ∈ S.seen (S.src e) ∧ k ∈ S.seen (S.dst e))
      (fun e => S.seen (S.src e) ∩ S.seen (S.dst e)) (fun _ _ => mem_inter.symm) f
      (fun e => Packing.arityCost v (.inr (.inl (S.src e)), .inr (.inl (S.dst e))))
  · exact by_key (fun k i => k ∈ S.reads i) S.reads (fun _ _ => Iff.rfl) f
      (fun i => Packing.arityCost v (.inr (.inl i.1), .inl i))

omit [Field F] in
private theorem traffic_item (f : K → ℕ) (i : Place C) :
    S.traffic f (.inl i) = ∑ k ∈ S.reads i, f k := by
  rw [expanded]
  simp [Packing.arityCost, ite_mul]

omit [Field F] in
private theorem traffic_storage (f : K → ℕ) (v : V) :
    S.traffic f (.inr (.inr v)) = ∑ k ∈ S.seen v, f k := by
  rw [expanded]
  simp [Packing.arityCost, ite_mul]

omit [Field F] in
private theorem traffic_hub (f : K → ℕ) (v : V) :
    S.traffic f (.inr (.inl v)) ≤
      (1 + Packing.degree (fun e => (S.src e, S.dst e)) v) * (∑ k ∈ S.seen v, f k) +
        ∑ i : Place C, if i.1 = v then ∑ k ∈ S.reads i, f k else 0 := by
  rw [expanded, Packing.degree_sum, add_mul, one_mul, sum_mul]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · simp [Packing.arityCost, ite_mul]
  · apply sum_le_sum
    intro e _
    simp only [Packing.arityCost, Sum.inr.injEq, Sum.inl.injEq]
    by_cases hi : S.src e = v
    · rw [hi]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset inter_subset_left)
    by_cases hj : S.dst e = v
    · rw [hj]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset inter_subset_right)
    simp [hi, hj]
  · simp [Packing.arityCost, ite_mul]

private theorem arity_eq (v : S.Vertex) :
    S.backdrop.base.arity v =
      Fintype.card {i // Sum.inl (S.left i) = v} + Fintype.card {i // Sum.inl (S.right i) = v} +
        S.traffic Y.width v := by
  simp only [Bundled.arity, traffic, Packing.arityCost, add_mul, sum_add_distrib, ite_mul,
    one_mul, zero_mul, add_assoc]
  congr! 4

private theorem degree_eq (v : S.Vertex) :
    S.backdrop.base.degree v = S.traffic (fun _ => 1) v := by
  simp only [Bundled.degree, traffic, Packing.arityCost, mul_one, sum_add_distrib]

theorem arity_item (i : Place C) :
    S.backdrop.base.arity (.inl i) = Fintype.card {j // S.left j = i} +
      Fintype.card {j // S.right j = i} + ∑ k ∈ S.reads i, Y.width k := by
  rw [arity_eq, traffic_item]
  simp [Fintype.card_subtype]

theorem arity_storage (v : V) : S.backdrop.base.arity (.inr (.inr v)) = ∑ k ∈ S.seen v, Y.width k := by
  rw [arity_eq, traffic_storage]
  simp

theorem arity_hub (v : V) : S.backdrop.base.arity (.inr (.inl v)) ≤
    (1 + Packing.degree (fun e => (S.src e, S.dst e)) v) * (∑ k ∈ S.seen v, Y.width k) +
      ∑ i : Place C, if i.1 = v then ∑ k ∈ S.reads i, Y.width k else 0 := by
  rw [arity_eq]
  simpa [Fintype.card_subtype] using S.traffic_hub Y.width v

theorem degree_item (i : Place C) : S.backdrop.base.degree (.inl i) = (S.reads i).card := by
  rw [degree_eq, traffic_item]
  simp

theorem degree_storage (v : V) : S.backdrop.base.degree (.inr (.inr v)) = (S.seen v).card := by
  rw [degree_eq, traffic_storage]
  simp

theorem degree_hub (v : V) : S.backdrop.base.degree (.inr (.inl v)) ≤
    (1 + Packing.degree (fun e => (S.src e, S.dst e)) v) * (S.seen v).card +
      ∑ i : Place C, if i.1 = v then (S.reads i).card else 0 := by
  rw [degree_eq]
  simpa using S.traffic_hub (fun _ => 1) v

end Unification.OmegaNetworks.Sphere.Layout.Sharing
end

/-! Raw numerical inputs to the layout estimates. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Sharing
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y) {h D T R g k : ℕ} {W : ℝ} {P : Input F a b h D T R g W}

def seamDegree (v : V) := Packing.degree (fun e => (S.src e, S.dst e)) v

def ordinaryLoad (v : V) :=
  (1 + S.seamDegree v) * (∑ k ∈ S.seen v, Y.width k) +
    ∑ i : Place C, if i.1 = v then ∑ k ∈ S.reads i, Y.width k else 0

def exteriorLoad (i : Place C) := Fintype.card {j // S.left j = i} + Fintype.card {j // S.right j = i}

def stationLoad (i : Place C) := S.exteriorLoad i + legWidth C i

variable {S} (G : S.Geo P k)

structure Geo.Budgets (d ℓ : ℕ) (e : E → ℕ) : Prop where
  occupied : (Fintype.card V : ℝ) * T ≤ W
  keys : ∀ v, (S.seen v).card ≤ D ^ k
  seams : ∀ v, S.seamDegree v ≤ D ^ k
  ordinary : ∀ v, (S.ordinaryLoad v : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 3)
  collectors : (Fintype.card {i // G.frozen i} : ℝ) * D * T ≤ k * W
  max : ∀ i, G.frozen i → S.stationLoad i ≤ k * (D : ℝ) * T
  square : (∑ i : {i // G.frozen i}, (S.stationLoad i.val) ^ 2) ≤ k * W * T
  residue : ∀ i, ¬ G.frozen i → legWidth C i ≤ T / (D : ℝ) ^ (ℓ + 3)
  chambers : ∀ v, S.backdrop.chamberLoad e v ≤ (T / (D : ℝ) ^ (ℓ + 2)) * Real.sqrt M
  total : (∑ i, legWidth C i) + (∑ j, seamWidth C e j) ≤ k * W * (1 + (d : ℝ))

end Unification.OmegaNetworks.Sphere.Layout.Sharing
end

/-! # Contact counts in a profile -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Finset Classical Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K} {e : E → ℕ}

omit [Field F] [Fintype E] in
theorem sum_place {R : Type*} [AddCommMonoid R] (f : Place C → R) (v : V) :
    (∑ i, if i.1 = v then f i else 0) = ∑ j, f ⟨v, j⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single v (fun x hx => by simp [hx])]
  simp

namespace Backdrop
variable (B : Backdrop C a b) (p : Profile C e) (L : ℕ)

theorem base_degree (v : B.base.V) :
    (B.emitted p L).degree (.inl v) =
      B.base.degree v + ∑ i, if B.owner i = v then 2 * M else 0 := by
  simp only [Bundled.degree, emitted, Attach.net, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    Sum.inl.injEq, reduceCtorEq, ite_false, sum_const_zero, add_zero, zero_add,
    arm, Grid.point]
  rw [← sum_add_distrib]
  simp [-sum_boole, two_mul, add_assoc]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : B.owner i = v <;> simp [h]

theorem degree_a (v : V) (j : Fin M) :
    (B.emitted p L).degree (.inr (.inl (v, j))) =
      Packing.degree (fun e => (B.src e, B.dst e)) v + (C v).stations.length := by
  rw [degree_sum]
  simp [-sum_boole, Bundled.degree, emitted, Attach.net, chambers, seamEnd, socket, Grid.map,
    Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and, arityCost, sum_add_distrib,
    sum_place, add_assoc]

theorem degree_b (v : V) (j : Fin M) :
    (B.emitted p L).degree (.inr (.inr (v, j))) = (C v).stations.length := by
  simp [-sum_boole, Bundled.degree, emitted, Attach.net, chambers, seamEnd, socket, Grid.map,
    Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and, sum_place]

end Backdrop
end Unification.OmegaNetworks.Sphere.Layout
end

/-! Numerical data of one terminal configuration, before chunk encoding. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Sharing
open Classical Finset Rounds
open SphereScale (q size budget probes)

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k : ℕ} {W : ℝ} {P : Input F a b h D T R g W}

def allocation (g ℓ : ℕ) := 64 * (budget g + 1) ^ 2 + 8 * (ℓ + 32) + 10

def energyAt (C : V → Surface.Cell F (M * r) (M * t) U E X) (L : ℕ) (i : Place C) :=
  L * (item C i).a + (item C i).b

/-- Here `L` is the characteristic power, `B` the block size and `m`
the number of private species. -/
structure Geo.Raw (G : S.Geo P k) (ℓ L B m : ℕ) (e : E → ℕ)
    (thin : Place C → Prop) (selector : K → Prop) : Prop where
  occupied : (Fintype.card V : ℝ) * D * T ≤ W
  seams : ∀ v, S.seamDegree v ≤ budget g
  seamEnergy : ∀ i, e i ≤ budget g * D ^ 2 * SphereScale.energy ℓ D (m * B)
  energy : ∀ i, energyAt C L i ≤ budget g * D ^ 2 * L * SphereScale.energy ℓ D (m * B)
  collected : (∑ i : {i // G.frozen i}, (energyAt C L i.val : ℝ)) ≤
    budget g * (L : ℝ) * size ℓ D * W
  collectors : (Fintype.card {i // G.frozen i} : ℝ) * D * T ≤ budget g * W
  exterior : ∀ i, G.frozen i → S.exteriorLoad i ≤ budget g * D * T
  square : (∑ i : {i // G.frozen i}, (S.exteriorLoad i.val : ℝ) ^ 2) ≤ budget g * W * T
  light : ∀ v, Fintype.card {i : Fin (C v).stations.length // thin ⟨v, i⟩} ≤ probes ℓ D
  heavy : ∀ v, Fintype.card {i : Fin (C v).stations.length // ¬thin ⟨v, i⟩} ≤ D ^ 5
  auxiliary : ∀ i, thin i → (item C i).a ≤ m * B ∧ (item C i).b ≤ m * (Routing.Private.energyConstant * B ^ 2)
  residue : ∀ i, ¬thin i → ¬G.frozen i → (item C i).a = 0
  keys : ∀ v, (S.seen v).card ≤ D ^ 14
  keyWidth : ∀ j, (Y.width j : ℝ) ≤ T / (q ℓ D : ℝ)
  selectorWidth : ∀ j, selector j → (Y.width j : ℝ) ≤ m * B / (q ℓ D : ℝ)
  reads : ∀ i, thin i → ∀ j ∈ S.reads i, selector j

end Unification.OmegaNetworks.Sphere.Layout.Sharing
end

/-! # Converting the two sphere energies to bit widths -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.SphereScale.Scales
open Real Sphere.Layout

variable {g ℓ D T L B m M r t : ℕ} (s : Scales g ℓ D T L B m)
include s

private theorem root_bound {x : ℕ} (h : x ≤ budget g * D ^ 2 * (m * B * size ℓ D) ^ 2) :
    sqrt (x : ℝ) ≤ budget g * (D : ℝ) * T := by
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hx : x ≤ (budget g * D * T) ^ 2 := calc
    _ ≤ budget g * D ^ 2 * (m * B * size ℓ D) ^ 2 := h
    _ ≤ (budget g) ^ 2 * D ^ 2 * T ^ 2 := by gcongr; exact Nat.le_self_pow (by decide) _; exact s.lower
    _ = _ := by ring
  exact_mod_cast hx

theorem public_root (a : ℕ) (h : a ≤ budget g * D ^ 2 * energy ℓ D (m * B)) :
    sqrt ((m : ℝ) * B * a) ≤ budget g * (D : ℝ) * T := by
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  apply s.root_bound
  exact (Nat.mul_le_mul_left (m * B) h).trans_eq (by unfold energy; ring)

theorem private_root (a : ℕ) (h : a ≤ budget g * D ^ 2 * L * energy ℓ D (m * B)) :
    sqrt ((m : ℝ) * a) * (q ℓ D : ℝ) ^ 2 ≤ budget g * (D : ℝ) * T := by
  have hh : (m * a) * (q ℓ D) ^ 4 ≤ budget g * D ^ 2 * (m * B * size ℓ D) ^ 2 := calc
    _ ≤ m * (budget g * D ^ 2 * L * energy ℓ D (m * B)) * (q ℓ D) ^ 4 := by gcongr
    _ = _ := by unfold energy; rw [s.block]; ring
  have hk := s.root_bound hh
  push_cast at hk
  rw [show (q ℓ D : ℝ) ^ 4 = ((q ℓ D : ℝ) ^ 2) ^ 2 by ring,
    sqrt_mul (by positivity), sqrt_sq (by positivity)] at hk
  exact hk

omit s in
theorem auxiliary_root (a : ℕ) (h : a ≤ m * (Routing.Private.energyConstant * B ^ 2)) :
    sqrt ((m : ℝ) * a) ≤ budget g * ((m : ℝ) * B) := by
  have hg : Routing.Private.energyConstant ≤ (budget g) ^ 2 :=
    (show Routing.Private.energyConstant ≤ budget g by have := overhead (g := g); omega).trans
      (Nat.le_self_pow (by decide) _)
  have hh : m * a ≤ (budget g * (m * B)) ^ 2 := calc
    _ ≤ m * (m * (Routing.Private.energyConstant * B ^ 2)) := Nat.mul_le_mul_left _ h
    _ ≤ m * (m * ((budget g) ^ 2 * B ^ 2)) := by gcongr
    _ = _ := by ring
  exact sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hh⟩

theorem small_species : (m : ℝ) * B ≤ T / (q ℓ D : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast s.qpos)]
  exact_mod_cast (Nat.mul_le_mul_left (m * B) (Nat.le_self_pow (by decide : 8 ≠ 0) _)).trans s.lower

theorem small_chunks : (chunks ℓ D : ℝ) ≤ T / (q ℓ D : ℝ) :=
  (show (chunks ℓ D : ℝ) ≤ m * B by exact_mod_cast s.smallM).trans s.small_species

/-- A record of the private state left by a crossing is a thin wire. -/
theorem hidden_width (j : ℕ) (hj : j ≤ budget g * D ^ 2 * L * energy ℓ D (m * B)) :
    (Sphere.Chunk.width m j : ℝ) ≤ T / (q ℓ D : ℝ) := by
  have hq : (0 : ℝ) < q ℓ D := by exact_mod_cast s.qpos
  have he : 8 * (budget g : ℝ) * D ≤ q ℓ D := by
    have hz : 8 * budget g * D ≤ q ℓ D := calc
      _ ≤ D * D * D := by gcongr <;> have := s.bound <;> have := s.large <;> omega
      _ = D ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right s.Dpos (by omega)
    exact_mod_cast hz
  have hT : 2 * (q ℓ D : ℝ) ≤ T := by
    have hz : 2 * q ℓ D ≤ T := calc
      _ ≤ q ℓ D * q ℓ D := Nat.mul_le_mul_right _ (by have := s.bound; have := s.Dle; omega)
      _ = chunks ℓ D := (pow_two _).symm
      _ ≤ T := s.smallM.trans ((Nat.le_mul_of_pos_right _ s.apos).trans s.lower)
    exact_mod_cast hz
  have hs : 8 * sqrt ((m : ℝ) * j) * q ℓ D ≤ T := by
    apply (mul_le_mul_iff_left₀ hq).mp
    linarith only [s.private_root j hj, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg T)]
  refine (Sphere.Chunk.width_le m j).trans ((le_div_iff₀ hq).mpr ?_)
  linarith only [hs, hT]

end Unification.OmegaNetworks.Rounds.SphereScale.Scales
end

/-! # Polynomial bounds on the physical vertex and bundle counts -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k d ℓ : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} (hb : G.Budgets d ℓ e) (p : Profile C e) (L : ℕ)

include hb

private theorem hub_degree (v : V) (hD : 4 ≤ D) :
    S.backdrop.base.degree (.inr (.inl v)) ≤ 3 * (D ^ k) ^ 2 := by
  have hr (i : Place C) := (card_le_card (S.within i)).trans (hb.keys i.1)
  have h := S.degree_hub v
  rw [sum_place] at h
  have hsum : (∑ j, (S.reads ⟨v, j⟩).card) ≤ D ^ k * D ^ k := calc
    _ ≤ (C v).stations.length * D ^ k := by
      simpa using sum_le_card_nsmul univ (fun j => (S.reads ⟨v, j⟩).card) (D ^ k) (fun i _ => hr _)
    _ ≤ _ := Nat.mul_le_mul_right _ (G.count v)
  calc
    _ ≤ (1 + D ^ k) * D ^ k + D ^ k * D ^ k := h.trans
      (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_left (hb.seams v) 1) (hb.keys v)) hsum)
    _ ≤ _ := by
      have hp : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
      nlinarith

theorem contacts_bound (hD : 4 ≤ D) (v : S.Position) :
    (S.backdrop.emitted p L).degree v ≤ 8 * (D ^ k) ^ 2 := by
  have h : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  rcases v with v | ⟨v, j⟩ | ⟨v, j⟩
  · rw [Backdrop.base_degree]
    rcases v with i | v | v
    · rw [degree_item]
      simp
      have hr := (card_le_card (S.within i)).trans (hb.keys i.1)
      nlinarith only [hr, h, G.chunks]
    · simp
      exact (hub_degree hb v hD).trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 8))
    · rw [degree_storage]
      simp
      nlinarith only [hb.keys v, h]
  · rw [Backdrop.degree_a]
    change S.seamDegree v + (C v).stations.length ≤ _
    nlinarith only [hb.seams v, G.count v, h]
  · rw [Backdrop.degree_b]
    nlinarith only [G.count v, h]

theorem size_bound (hD : 4 ≤ D) :
    ((Fintype.card (S.backdrop.emitted p L).V : ℝ) + Fintype.card (S.backdrop.emitted p L).E) * T ≤
      (D : ℝ) ^ radius k * W := by
  let Z := S.backdrop.emitted p L
  have hp : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  have hc : Fintype.card (Place C) ≤ Fintype.card V * D ^ k := by
    rw [Fintype.card_sigma]
    simpa using sum_le_card_nsmul univ (fun v => (C v).stations.length) (D ^ k)
      (fun v _ => G.count v)
  have hv : Fintype.card Z.V ≤ Fintype.card V * (5 * D ^ k) := by
    change Fintype.card S.Position ≤ _
    simp only [Position, Vertex, Grid, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith only [hc, Nat.mul_le_mul_left (Fintype.card V) hp, Nat.mul_le_mul_left (Fintype.card V) G.chunks]
  have he : Fintype.card Z.E ≤ Fintype.card Z.V * (8 * (D ^ k) ^ 2) := by
    have hsum := sum_le_card_nsmul univ Z.degree (8 * (D ^ k) ^ 2) (fun v _ => contacts_bound hb p L hD v)
    rw [Bundled.degree_total, card_univ, smul_eq_mul] at hsum
    omega
  have h : Fintype.card Z.V + Fintype.card Z.E ≤ Fintype.card V * D ^ radius k := calc
    _ ≤ Fintype.card Z.V * (1 + 8 * (D ^ k) ^ 2) := by rw [mul_add, mul_one]; omega
    _ ≤ Fintype.card V * (5 * D ^ k) * (1 + 8 * (D ^ k) ^ 2) := Nat.mul_le_mul_right _ hv
    _ ≤ Fintype.card V * (64 * (D ^ k) ^ 3) := by
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (D ^ k)]
    _ ≤ _ := Nat.mul_le_mul_left _ (polynomial hD k)
  calc
    _ ≤ ((Fintype.card V : ℝ) * (D : ℝ) ^ radius k) * T := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast h
    _ = (D : ℝ) ^ radius k * (Fintype.card V * T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb.occupied (by positivity)

end Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo
end

/-! # The ordinary selector and residue wires fit the small budget -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Sharing
open Classical Finset Rounds
open SphereScale (Scales q size budget probes)

private theorem part_bound {I : Type} [Fintype I] (p : I → Prop) (a b : ℝ) (f : I → ℝ)
    (ha : ∀ i, p i → f i ≤ a) (hb : ∀ i, ¬ p i → f i ≤ b) :
    ∑ i, f i ≤ Fintype.card {i // p i} * a + Fintype.card {i // ¬p i} * b := by
  calc
    _ ≤ ∑ i, if p i then a else b := sum_le_sum (fun i _ => by
      split_ifs with h
      · exact ha i h
      · exact hb i h)
    _ = _ := by simp [sum_ite, Fintype.card_subtype]

variable {F U X E V K : Type} [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}

namespace Geo.Raw

variable (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)

include hr in
theorem station_sum (v : V) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (f : Place C → ℝ)
    (hf : ∀ i, thin i → f i ≤ a) (hg : ∀ i, ¬ thin i → f i ≤ b) :
    ∑ j, f ⟨v, j⟩ ≤ (probes ℓ D : ℝ) * a + (D : ℝ) ^ 5 * b := by
  refine (part_bound (fun j => thin ⟨v, j⟩) a b (fun j => f ⟨v, j⟩)
    (fun j => hf ⟨v, j⟩) (fun j => hg ⟨v, j⟩)).trans ?_
  gcongr
  · exact_mod_cast hr.light v
  · exact_mod_cast hr.heavy v

theorem room (hD : 1 ≤ D) {z : ℕ} (hz : z ≤ 29) :
    (D : ℝ) ^ z * (T / (q ℓ D : ℝ)) ≤ T / (D : ℝ) ^ (ℓ + 3) := by
  have h : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  unfold q
  rw [Nat.cast_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm ((D : ℝ) ^ z), mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by omega)) (by positivity)

include hr s in
theorem ordinary_small (v : V) : (S.ordinaryLoad v : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 3) := by
  have hD : 1600 ≤ (D : ℝ) := by exact_mod_cast (show 1600 ≤ D by have := s.bound; omega)
  have hD' : 1 ≤ (D : ℝ) := by linarith
  let x := T / (q ℓ D : ℝ)
  let y := (m : ℝ) * B / (q ℓ D : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hxy : size ℓ D * y ≤ x := by
    unfold x y
    rw [← mul_div_assoc, mul_comm (size ℓ D : ℝ)]
    gcongr
    exact_mod_cast s.lower
  have per (u : V) (l : Finset K) (hl : l ⊆ S.seen u) (z : ℝ) (hz : 0 ≤ z)
      (hw : ∀ i ∈ l, (Y.width i : ℝ) ≤ z) : ∑ i ∈ l, (Y.width i : ℝ) ≤ (D : ℝ) ^ 14 * z := by
    calc
      _ ≤ l.card * z := by simpa using sum_le_card_nsmul l _ z hw
      _ ≤ _ := by gcongr; exact_mod_cast (card_le_card hl).trans (hr.keys u)
  have hv := per v (S.seen v) Subset.rfl x hx (fun k _ => hr.keyWidth k)
  let f (i : Place C) := ∑ j ∈ S.reads i, (Y.width j : ℝ)
  have hh := hr.station_sum v ((D : ℝ) ^ 14 * y) ((D : ℝ) ^ 14 * x) (by positivity) (by positivity) f
    (fun i hi => per i.1 _ (S.within i) y hy (fun j hj => hr.selectorWidth j (hr.reads i hi j hj)))
    (fun i _ => per i.1 _ (S.within i) x hx (fun j _ => hr.keyWidth j))
  have hd : (1 : ℝ) + S.seamDegree v ≤ (D : ℝ) ^ 2 := by
    have : (S.seamDegree v : ℝ) ≤ D := by exact_mod_cast (hr.seams v).trans (by have := s.large; omega)
    nlinarith
  have hl : (probes ℓ D : ℝ) * ((D : ℝ) ^ 14 * y) ≤ (D : ℝ) ^ 16 * x := by
    calc
      _ = 1600 * (D : ℝ) ^ 15 * (size ℓ D * y) := by unfold probes; push_cast; ring
      _ ≤ D * (D : ℝ) ^ 15 * x := by gcongr
      _ = _ := by ring
  have hsum : (S.ordinaryLoad v : ℝ) ≤ 2 * (D : ℝ) ^ 16 * x + (D : ℝ) ^ 19 * x := by
    unfold ordinaryLoad
    rw [sum_place]
    push_cast
    have := mul_le_mul hd hv (by positivity) (by positivity)
    unfold f at hh
    linarith only [this, hh, hl]
  refine hsum.trans (le_trans ?_ (room s.Dpos (show 20 ≤ 29 by decide)))
  change _ ≤ (D : ℝ) ^ 20 * x
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD' (by decide : 16 ≤ 19)) hx
  have h₂ := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ D by linarith) (show 0 ≤ (D : ℝ) ^ 19 * x by positivity)
  linarith only [h₁, h₂]

end Geo.Raw
end Unification.OmegaNetworks.Sphere.Layout.Sharing
end

/-!
# Three kinds of legs

A public seam and a collector can use the full local energy budget.
A private residue gains the square root of the species ratio. An
untouched auxiliary has the smaller, per-block energy bounds.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds Real
open SphereScale (Scales q size budget chunks)

variable {F U X E V K : Type} [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)

include hr s

private theorem first_bound (i : Place C) :
    (item C i).a ≤ budget g * D ^ 2 * SphereScale.energy ℓ D (m * B) := by
  apply Nat.le_of_mul_le_mul_left _ s.pos
  calc
    _ ≤ energyAt C L i := Nat.le_add_right _ _
    _ ≤ _ := (hr.energy i).trans_eq (by ring)

omit s in
private theorem second_bound (i : Place C) :
    (item C i).b ≤ budget g * D ^ 2 * L * SphereScale.energy ℓ D (m * B) :=
  (Nat.le_add_left _ _).trans (hr.energy i)

omit hr in
private theorem rounds_le : (SphereScale.chunks ℓ D : ℝ) ≤ budget g * (D : ℝ) * T := by
  have hk : 1 ≤ budget g * D := Nat.mul_pos (by have := SphereScale.budget_large g; omega) s.Dpos
  have h := (s.smallM.trans ((Nat.le_mul_of_pos_right _ s.apos).trans s.lower)).trans
    (Nat.le_mul_of_pos_left T hk)
  exact_mod_cast h

include ha hM in
theorem seam_le (i : E) : seamWidth C e i ≤ 5 * (budget g : ℝ) * D * T := by
  unfold seamWidth proxy
  have he : (M : ℝ) * r = m * B := by exact_mod_cast ha
  rw [he, hM]
  linarith only [s.public_root _ (hr.seamEnergy i), rounds_le s]

include ha hb hM

omit hr s hM [Fintype E] [Fintype V] in
theorem leg_eq (i : Place C) :
    legWidth C i = 4 * sqrt ((m : ℝ) * B * (item C i).a) +
      4 * sqrt ((m : ℝ) * (item C i).b) + 2 * M := by
  have he : (M : ℝ) * r = m * B := by exact_mod_cast ha
  have hf : (M : ℝ) * t = m := by exact_mod_cast hb
  unfold legWidth proxy
  rw [he, hf]
  ring

theorem leg_le (i : Place C) : legWidth C i ≤ 10 * (budget g : ℝ) * D * T := by
  have h₁ := s.public_root _ (first_bound hr s i)
  have h₂ := s.private_root _ (second_bound hr i)
  have hq : 1 ≤ (q ℓ D : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast s.qpos)
  have hh := (le_mul_of_one_le_right (sqrt_nonneg _) hq).trans h₂
  rw [leg_eq ha hb, show (M : ℝ) = SphereScale.chunks ℓ D by rw [hM]]
  linarith only [h₁, hh, rounds_le s]

theorem thin_le (i : Place C) (hi : thin i) : legWidth C i ≤ 10 * (budget g : ℝ) * ((m : ℝ) * B) := by
  obtain ⟨h₁, h₂⟩ := hr.auxiliary i hi
  have hm : (M : ℝ) ≤ m * B := by rw [hM]; exact_mod_cast s.smallM
  have h₃ : sqrt ((m : ℝ) * B * (item C i).a) ≤ m * B := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [pow_two]
    gcongr
    exact_mod_cast h₁
  have h₄ : (m : ℝ) * B ≤ budget g * ((m : ℝ) * B) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ budget g by
      have := SphereScale.budget_large g; omega))
  rw [leg_eq ha hb]
  linarith only [h₃, h₄, hm, SphereScale.Scales.auxiliary_root (g := g) _ h₂]

theorem residue_le (i : Place C) (hi : ¬G.frozen i) :
    legWidth C i ≤ (D : ℝ) ^ 3 * (T / (q ℓ D : ℝ)) := by
  have hD : 16 ≤ (D : ℝ) := by exact_mod_cast (show 16 ≤ D by have := s.bound; omega)
  have hg : (budget g : ℝ) ≤ D := by exact_mod_cast (show budget g ≤ D by have := s.large; omega)
  have hq : 1 ≤ (q ℓ D : ℝ) := by exact_mod_cast s.qpos
  have hv : 10 * (budget g : ℝ) ≤ (D : ℝ) ^ 3 := by nlinarith [sq_nonneg ((D : ℝ) - 4)]
  by_cases hthin : thin i
  · exact (hr.thin_le s ha hb hM i hthin).trans (mul_le_mul hv s.small_species (by positivity) (by positivity))
  · have hk := s.private_root _ (second_bound hr i)
    have hh : sqrt ((m : ℝ) * (item C i).b) * (q ℓ D : ℝ) ≤ (budget g : ℝ) * D * T :=
      (mul_le_mul_of_nonneg_left (by nlinarith : (q ℓ D : ℝ) ≤ (q ℓ D : ℝ) ^ 2) (sqrt_nonneg _)).trans hk
    have hm : (M : ℝ) * (q ℓ D : ℝ) ≤ T := (le_div_iff₀ (by positivity)).mp (hM ▸ s.small_chunks)
    have hd : 4 * (budget g : ℝ) * D + 2 ≤ (D : ℝ) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg D),
        mul_le_mul_of_nonneg_right hD (sq_nonneg (D : ℝ))]
    rw [leg_eq ha hb, hr.residue i hthin hi, Nat.cast_zero, mul_zero, sqrt_zero, mul_zero,
      zero_add, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [hh, hm, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg T)]

end Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo.Raw
end

/-! # The frozen square budget after chunk encoding -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds Real
open SphereScale (Scales size budget)

variable {F U X E V K : Type} [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)

private theorem three_sq (x y z : ℝ) :
    (4 * x + 4 * y + 2 * z) ^ 2 ≤ 48 * (x ^ 2 + y ^ 2) + 12 * z ^ 2 := by
  nlinarith only [sq_nonneg (2 * x - 2 * y), sq_nonneg (2 * x - z), sq_nonneg (2 * y - z)]

include s ha hb
omit [Fintype E] [Fintype V] in
private theorem leg_square (i : Place C) :
    legWidth C i ^ 2 ≤ 48 * ((m : ℝ) * B / L) * energyAt C L i + 12 * (M : ℝ) ^ 2 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast s.pos
  have hB : (L : ℝ) ≤ B := by
    exact_mod_cast (s.block ▸ Nat.le_mul_of_pos_right L (pow_pos s.qpos 4))
  have h : (m : ℝ) * B * (item C i).a + m * (item C i).b ≤ (m : ℝ) * B / L * energyAt C L i := by
    unfold energyAt
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left hB (show 0 ≤ (m : ℝ) * (item C i).b by positivity)]
  rw [leg_eq ha hb]
  refine (three_sq _ _ _).trans ?_
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
  linarith only [h]

include hr hM

theorem frozen_square :
    (∑ i : {i // G.frozen i}, (S.stationLoad i.val) ^ 2) ≤ 122 * (budget g : ℝ) * W * T := by
  have hW : 0 ≤ W := le_trans (by positivity) hr.occupied
  have hL : (0 : ℝ) < L := by exact_mod_cast s.pos
  have hm : M ≤ T := hM ▸ s.smallM.trans ((Nat.le_mul_of_pos_right _ s.apos).trans s.lower)
  let N := Fintype.card {i // G.frozen i}
  have hm' : (N : ℝ) * M ^ 2 ≤ (budget g : ℝ) * W * T := calc
    _ ≤ (N : ℝ) * T ^ 2 := by gcongr
    _ ≤ N * (D : ℝ) * T * T := by
      rw [pow_two, ← mul_assoc]
      gcongr
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast s.Dpos)
    _ ≤ _ := mul_le_mul_of_nonneg_right hr.collectors (by positivity)
  let c := (m : ℝ) * B / L
  have hc : c * (∑ i : {i // G.frozen i}, (energyAt C L i.val : ℝ)) ≤
      (budget g : ℝ) * W * T := calc
    _ ≤ c * ((budget g : ℝ) * L * size ℓ D * W) :=
      mul_le_mul_of_nonneg_left hr.collected (by unfold c; positivity)
    _ = (budget g : ℝ) * W * ((m : ℝ) * B * size ℓ D) := by unfold c; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast s.lower) (by positivity)
  have hp (i : {i // G.frozen i}) : S.stationLoad i.val ^ 2 ≤
      2 * (S.exteriorLoad i.val : ℝ) ^ 2 + 96 * c * energyAt C L i.val + 24 * (M : ℝ) ^ 2 := by
    unfold stationLoad c
    nlinarith only [leg_square s ha hb i.val, sq_nonneg ((S.exteriorLoad i.val : ℝ) - legWidth C i.val)]
  have := sum_le_sum (fun i (_ : i ∈ univ) => hp i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at this
  unfold N at hm'
  linarith only [this, hc, hm', hr.square]

end Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo.Raw
end

/-! # Charges of insertion tables, hubs, and storage positions -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Sharing
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y) {e : E → ℕ} (p : Profile C e) (L : ℕ)

omit [Field F] [Fintype K] in
theorem seen_load (v : V) : ∑ i ∈ S.seen v, Y.width i ≤ S.ordinaryLoad v := by
  unfold ordinaryLoad
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ _)

theorem item_load (i : Place C) :
    ((S.backdrop.emitted p L).arity (.inl (.inl i)) : ℝ) ≤ S.stationLoad i + S.ordinaryLoad i.1 := by
  have hs := S.backdrop.station_le p L (.inl i)
  have hu := (sum_le_sum_of_subset (f := Y.width) (S.within i)).trans (S.seen_load i.1)
  have hp : push S.backdrop.owner (legWidth C) (.inl i) = legWidth C i := by
    simp [push]
  rw [hp, arity_item] at hs
  unfold stationLoad exteriorLoad
  have hv : ((∑ k ∈ S.reads i, Y.width k : ℕ) : ℝ) ≤ S.ordinaryLoad i.1 := Nat.cast_le.mpr hu
  push_cast at hs hv ⊢
  linarith only [hs, hv]

theorem hubs_load (v : V ⊕ V) :
    ((S.backdrop.emitted p L).arity (.inl (.inr v)) : ℝ) ≤ S.ordinaryLoad (Sum.elim id id v) := by
  have hs := S.backdrop.station_le p L (.inr v)
  have hp : push S.backdrop.owner (legWidth C) (.inr v) = 0 := by simp [push]
  rw [hp, add_zero] at hs
  refine hs.trans (Nat.cast_le.mpr ?_)
  cases v with
  | inl v => exact S.arity_hub v
  | inr v => rw [arity_storage]; exact S.seen_load v

theorem total_base : ∑ i, S.backdrop.base.width i ≤ ∑ v, S.ordinaryLoad v := by
  have h := S.backdrop.base.width_le_source (fun v : V => .inr (.inl v))
    (fun e => ⟨(S.start e.2).val, rfl⟩)
  exact h.trans (sum_le_sum (fun v _ => S.arity_hub v))

theorem ties_zero (i j : Place C) :
    (S.backdrop.emitted p L).ties (.inl (.inl i)) (.inl (.inl j)) = 0 := by
  have he (e : (S.backdrop.emitted p L).E) :
      (∀ w, (S.backdrop.emitted p L).src e ≠ .inl (.inl w)) ∨
        (∀ w, (S.backdrop.emitted p L).dst e ≠ .inl (.inl w)) := by
    rcases e with e | e | e
    · left; intro w h; cases h
    · left; intro w h; cases h
    · right; intro w h; cases h
  unfold Bundled.ties
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro e _
  rcases he e with hs | ht
  · rw [ite_eq_right (fun h => hs i h.1), ite_eq_right (fun h => hs j h.2), zero_add]
  · rw [ite_eq_right (fun h => ht j h.2), ite_eq_right (fun h => ht i h.1), zero_add]

end Unification.OmegaNetworks.Sphere.Layout.Sharing
end

/-! # Concentration estimates for an emitted profile -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k d ℓ : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  (G : S.Geo P k) (hD : D = 2 ^ d) (hd : 4 ≤ D)
  {e : E → ℕ} (hb : G.Budgets d ℓ e) (p : Profile C e) (L : ℕ)

include hd hb

private theorem ordinary_le (v : V) : (S.ordinaryLoad v : ℝ) ≤ T :=
  (hb.ordinary v).trans (div_le_self (by positivity)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ D by omega))))

private theorem sum_width : (∑ i, ((S.backdrop.emitted p L).width i : ℝ)) ≤
    (k + 1) * W * (1 + (d : ℝ)) := by
  have hp : (∑ i, (S.backdrop.base.width i : ℝ)) ≤ W := calc
    _ ≤ ∑ v, (S.ordinaryLoad v : ℝ) := by exact_mod_cast S.total_base
    _ ≤ (Fintype.card V : ℝ) * T := by
      simpa using sum_le_card_nsmul univ _ _ (fun v _ => G.ordinary_le hd hb v)
    _ ≤ _ := hb.occupied
  have hw : 0 ≤ W := (by positivity : 0 ≤ (Fintype.card V : ℝ) * T) |>.trans hb.occupied
  linarith only [S.backdrop.emitted_width p L, hp, hb.total, mul_nonneg hw (Nat.cast_nonneg d)]

private theorem max_core (v : (G.layout hD hd p L).Mobile) :
    ((S.backdrop.emitted p L).arity v.val : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 2) := by
  let B := (T : ℝ) / (D : ℝ) ^ (ℓ + 3)
  have h₀ : 0 ≤ B := by unfold B; positivity
  have hcap : 2 * B ≤ T / (D : ℝ) ^ (ℓ + 2) := by
    unfold B
    rw [show ℓ + 3 = (ℓ + 2) + 1 by omega, pow_succ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (2 : ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by omega)
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (T : ℝ) * (D : ℝ) ^ (ℓ + 2) by positivity)]
  obtain ⟨(i | v) | s, hv⟩ := v
  · have hi : ¬ G.frozen i := fun h => hv ((G.fixed_item hD hd p L _).mpr h)
    have hl (j) : S.left j ≠ i := fun h => hi (h ▸ G.left j)
    have hr (j) : S.right j ≠ i := fun h => hi (h ▸ G.right j)
    have hload := S.item_load p L i
    simp [stationLoad, exteriorLoad, hl, hr] at hload
    have hi' := (add_le_add (hb.residue i hi) (hb.ordinary i.1))
    exact (hload.trans hi').trans (by rw [← two_mul]; exact hcap)
  · exact ((S.hubs_load p L v).trans (hb.ordinary _)).trans ((le_mul_of_one_le_left h₀ (by norm_num)).trans hcap)
  · have hm : 0 < M := by
      rcases s with ⟨_, j⟩ | ⟨_, j⟩ <;> exact Nat.zero_lt_of_lt j.isLt
    exact (mul_le_mul_iff_left₀ (by positivity : 0 < Real.sqrt M)).mp
      ((S.backdrop.chamber_le p L s).trans (hb.chambers _))

private theorem square_frozen :
    (∑ v : (G.layout hD hd p L).Frozen, ((S.backdrop.emitted p L).arity v.val : ℝ) ^ 2) ≤
      radius k * W * T := by
  have hW : 0 ≤ W := le_trans (by positivity) hb.occupied
  have hcount : (Fintype.card {i // G.frozen i} : ℝ) * T ≤ k * W := calc
    _ ≤ Fintype.card {i // G.frozen i} * (D : ℝ) * T := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ D by omega))
    _ ≤ _ := hb.collectors
  rw [← (G.frozenEquiv hD hd p L).sum_comp]
  calc
    _ ≤ ∑ i : {i // G.frozen i}, (2 * (S.stationLoad i.val) ^ 2 + 2 * (T : ℝ) ^ 2) := by
      apply sum_le_sum
      intro i _
      have ht := (S.item_load p L i.val).trans (add_le_add_right (G.ordinary_le hd hb i.val.1) _)
      have h₁ := pow_le_pow_left₀ (by positivity) ht 2
      change ((S.backdrop.emitted p L).arity (.inl (.inl i.val)) : ℝ) ^ 2 ≤ _
      nlinarith only [h₁, sq_nonneg (S.stationLoad i.val - T)]
    _ = 2 * (∑ i : {i // G.frozen i}, (S.stationLoad i.val) ^ 2) +
        2 * (Fintype.card {i // G.frozen i} * T) * T := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ 4 * (k : ℝ) * W * T := by
      linarith only [hb.square, mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg T)]
    _ ≤ _ := by gcongr; exact_mod_cast (show 4 * k ≤ radius k by unfold radius; omega)

theorem caps : (G.layout hD hd p L).Caps P ℓ := by
  have hW : 0 ≤ W := le_trans (by positivity) hb.occupied
  have hrad : 2 * (k + 1) ≤ radius k := by unfold radius; omega
  refine ⟨G.host_count hd, size_bound hb p L hd, ?_, ?_, ?_, G.square_frozen hD hd hb p L,
    G.max_core hD hd hb p L, ?_, ?_, ?_⟩
  · intro v
    refine ((contacts_bound hb p L hd v).trans ?_).trans (polynomial hd k)
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by positivity) (by decide))
  · rw [← Fintype.card_congr (G.frozenEquiv hD hd p L)]
    exact hb.collectors.trans (by gcongr; omega)
  · intro v
    obtain ⟨i, rfl⟩ := (G.frozenEquiv hD hd p L).surjective v
    calc
      _ ≤ S.stationLoad i.val + S.ordinaryLoad i.val.1 := S.item_load p L i.val
      _ ≤ (k : ℝ) * D * T + T := add_le_add (hb.max _ i.property) (G.ordinary_le hd hb _)
      _ ≤ ((k : ℝ) + 1) * D * T := by
        have hh : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
        linarith only [le_mul_of_one_le_left (Nat.cast_nonneg T) hh]
      _ ≤ _ := by gcongr; exact_mod_cast (show k + 1 ≤ radius k by omega)
  · intro v w
    obtain ⟨i, rfl⟩ := (G.frozenEquiv hD hd p L).surjective v
    obtain ⟨j, rfl⟩ := (G.frozenEquiv hD hd p L).surjective w
    change ((S.backdrop.emitted p L).ties (.inl (.inl i.val)) (.inl (.inl j.val)) : ℝ) ≤ _
    rw [ties_zero, Nat.cast_zero]
    positivity
  · have hx := G.external hD hd p L
    have hh := (S.backdrop.emitted p L).sum_mobile (fun v => ¬ (G.layout hD hd p L).fixed v)
      (fun i he => he (hx.1 i)) (fun i he => he (hx.2 i))
    calc
      _ ≤ 2 * (∑ i, ((S.backdrop.emitted p L).width i : ℝ)) := by exact_mod_cast hh
      _ ≤ 2 * ((k + 1) * W * (1 + (d : ℝ))) := mul_le_mul_of_nonneg_left (G.sum_width hd hb p L) (by positivity)
      _ = (2 * ((k : ℝ) + 1)) * W * (1 + d) := by ring
      _ ≤ _ := by gcongr; exact_mod_cast hrad
  · exact (G.sum_width hd hb p L).trans (by gcongr; exact_mod_cast (show k + 1 ≤ radius k by omega))

variable {u : ℕ} (hu : 0 < u)

abbrev output := (G.layout hD hd p L).finish (G.external hD hd p L) hu

omit hb in
theorem sum_output (x : Val a) (y : Val b) :
    ∑ p : Profile C e, p.sign * (G.output hD hd p L hu).diagram.eval x y =
      ∑ s, Surface.eval L C e (S.param x y s) := by
  rw [← S.eval x y (Surface.eval L C e)]
  have ht := S.backdrop.expansion (d := e) L Profile.widths x y
  refine Eq.trans ?_ (ht.trans ?_)
  · apply sum_congr rfl
    intro p _
    rw [output, Fanout.eval_finish, Bundled.eval_diagram]
  · congr!

theorem concentrated {N : ℕ} (hN : Fanout.exponent (radius k) ℓ ≤ N) (hs : u * D ^ N ≤ T) :
    Concentrated P (G.output hD hd p L hu) N d ℓ :=
  (G.layout hD hd p L).concentrated P hD hd (by unfold radius; omega) hN hu hs _
    (G.caps hD hd hb p L)

end Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo
end

/-! # Endpoints retained by loop removal -/

noncomputable section
namespace Unification.OmegaNetworks.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)

abbrev LocalLoop (v : G.V) := {e : G.E // G.source e = v ∧ G.target e = v}

variable [Field F]

def embedEnd : G.removeLoops.End ↪ G.End :=
  let c : G.removeLoops.E ↪ G.E := ⟨Subtype.val, Subtype.val_injective⟩
  ((Function.Embedding.refl (slots a)).sumMap c).sumMap ((Function.Embedding.refl (slots b)).sumMap c)

theorem station_embedEnd (p : G.removeLoops.End) :
    G.station (G.embedEnd p) = G.removeLoops.station p := by
  rcases p with (p|p)|(p|p) <;> rfl

end Unification.OmegaNetworks.Diagram
end

/-!
# The local order of a station's ports

Each side begins with its exterior bits. Named internal bundles follow
in the chosen order, with ascending offsets inside each bundle.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order
open Transcript Finset

abbrev View := List Bool × List (List Bool)
abbrev Recipe (F : Type) := View → View → F

structure Panel where
  ext : ℕ
  count : ℕ
  width : Fin count → ℕ

namespace Panel
variable (P : Panel)

def size := ∑ i, P.width i
abbrev Inner := Σ i, Fin (P.width i)
abbrev Port := Fin P.ext ⊕ P.Inner

def wire := Wire.pair (word P.ext) (word P.size)

theorem wd_wire : wd P.wire = P.ext + P.size := by simp [wire, wd, wd_word]

private def bitOrder (n : ℕ) := (positions (word n)).trans (finCongr (wd_word n))

private def serial : Fin P.size ≃ P.Inner :=
  (Fintype.orderIsoFinOfCardEq (Lex P.Inner) (by simp [size, Inner])).toEquiv.trans ofLex

def port : slots P.wire ≃ P.Port :=
  (bitOrder P.ext).sumCongr ((bitOrder P.size).trans P.serial)

def number (i : P.Port) := ((positions P.wire) (P.port.symm i)).val

def block : P.Port → ℕ := Sum.elim (fun _ => 0) (fun i => i.1.val + 1)

theorem block_le (i : P.Port) : P.block i ≤ P.count := by
  cases i with
  | inl _ => exact Nat.zero_le _
  | inr i => exact i.1.isLt

private theorem bitOrder_val (n : ℕ) (i : Fin n) :
    ((positions (word n)) ((bitOrder n).symm i)).val = i.val := by
  simp [bitOrder]

theorem number_ext (i : Fin P.ext) : P.number (.inl i) = i.val := by
  change ((positions (word P.ext)) ((bitOrder P.ext).symm i)).val = _
  exact bitOrder_val _ _

theorem number_inner (i : P.Inner) :
    P.number (.inr i) = P.ext + Processor.start P.width i.1 + i.2.val := by
  change wd (word P.ext) + ((positions (word P.size)) ((bitOrder P.size).symm (P.serial.symm i))).val = _
  rw [wd_word, bitOrder_val, Nat.add_assoc]
  congr 1
  exact Processor.serial_rank _ _ (toLex i)

theorem monotone (i j : P.Port) (h : P.number i ≤ P.number j) : P.block i ≤ P.block j := by
  cases i with
  | inl _ => exact Nat.zero_le _
  | inr i =>
    rw [number_inner] at h
    cases j with
    | inl j => rw [number_ext] at h; have := j.isLt; omega
    | inr j =>
      rw [number_inner] at h
      change i.1.val + 1 ≤ j.1.val + 1
      by_contra! he
      have hj : j.1 < i.1 := Fin.lt_def.mpr (by omega)
      have hh := Processor.start_left P.width _ _ hj
      have := j.2.isLt
      omega

def view (x : Val P.wire) : View :=
  (List.ofFn fun i => bits P.wire x (P.port.symm (.inl i)),
    List.ofFn fun j : Fin P.count => List.ofFn fun i => bits P.wire x (P.port.symm (.inr ⟨j, i⟩)))

def table {F : Type} (Q : Panel) (f : Recipe F) : Table F :=
  ⟨P.wire, Q.wire, fun x y => f (P.view x) (Q.view y)⟩

end Panel
end Unification.OmegaNetworks.Sphere.Order
end

/-! Incidence bijections with independently prescribed local orders. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order
open Transcript Finset Classical

variable {X V E : Type} {f : X → V}

structure Enum (f : X → V) where
  count : V → ℕ
  elem : ∀ v, Fin (count v) ≃ {x // f x = v}

namespace Enum
def any [Fintype X] (f : X → V) : Enum f :=
  ⟨fun v => Fintype.card {x // f x = v}, fun _ => (Fintype.equivFin _).symm⟩

variable (B : Enum f)

def full : (Σ v, Fin (B.count v)) ≃ X :=
  (Equiv.sigmaCongrRight B.elem).trans (Equiv.sigmaFiberEquiv f)

abbrev get (v : V) (i : Fin (B.count v)) := B.full ⟨v, i⟩

def index (x : X) := (B.elem (f x)).symm ⟨x, rfl⟩

theorem owner (v : V) (i : Fin (B.count v)) : f (B.get v i) = v := (B.elem v i).property

@[simp] theorem get_index (x : X) : B.get (f x) (B.index x) = x :=
  congrArg Subtype.val ((B.elem (f x)).apply_symm_apply ⟨x, rfl⟩)

theorem count_eq [Fintype X] (v : V) : B.count v = Fintype.card {x // f x = v} :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr (B.elem v))

end Enum

structure Side (f : X → V) (g : E → V) where
  ext : Enum f
  inner : Enum g

namespace Side

variable {g : E → V} (S : Side f g) (w : E → ℕ)

abbrev panel (v : V) : Panel :=
  ⟨S.ext.count v, S.inner.count v, fun j => w (S.inner.get v j)⟩

abbrev Bit := Σ e, Fin (w e)

def ports : (Σ v, slots (S.panel w v).wire) ≃ X ⊕ Bit w :=
  (Equiv.sigmaCongrRight fun v => (S.panel w v).port).trans <|
    (Equiv.sigmaSumDistrib _ _).trans <|
      S.ext.full.sumCongr ((Equiv.sigmaAssoc fun v j => Fin (w (S.inner.get v j))).symm.trans
        (Equiv.sigmaCongrLeft (β := fun e => Fin (w e)) S.inner.full))

theorem ports_ext (v : V) (i : Fin (S.ext.count v)) :
    S.ports w ⟨v, (S.panel w v).port.symm (.inl i)⟩ = .inl (S.ext.get v i) := by
  simp [ports, Enum.get, Equiv.sigmaAssoc]

theorem ports_inner (v : V) (i : Fin (S.inner.count v)) (k : Fin (w (S.inner.get v i))) :
    S.ports w ⟨v, (S.panel w v).port.symm (.inr ⟨i, k⟩)⟩ = .inr ⟨S.inner.get v i, k⟩ := by
  simp [ports, Enum.get, Equiv.sigmaAssoc]

theorem owner (i : X ⊕ Bit w) :
    ((S.ports w).symm i).1 = Sum.elim f (fun e => g e.1) i := by
  obtain ⟨⟨v, k⟩, rfl⟩ := (S.ports w).surjective i
  rw [Equiv.symm_apply_apply]
  obtain ⟨j|⟨j, l⟩, rfl⟩ := (S.panel w v).port.symm.surjective k
  · rw [S.ports_ext w v j]; exact (S.ext.owner _ _).symm
  · rw [S.ports_inner w v j l]; exact (S.inner.owner _ _).symm

def peer (i : Bit w) : V × ℕ :=
  let s := (S.ports w).symm (.inr i)
  (s.1, (positions (S.panel w s.1).wire s.2).val)

theorem peer_offset (e : E) : ∃ n : ℕ, ∀ k, S.peer w ⟨e, k⟩ = (g e, n + k.val) := by
  obtain ⟨⟨v, i⟩, rfl⟩ := S.inner.full.surjective e
  refine ⟨S.ext.count v + Processor.start (S.panel w v).width i, fun k => ?_⟩
  change S.peer w ⟨S.inner.get v i, k⟩ = (g (S.inner.get v i), _)
  unfold peer
  rw [← ports_inner, Equiv.symm_apply_apply, S.inner.owner]
  exact congrArg (fun n => (v, n)) ((S.panel w v).number_inner ⟨i, k⟩)

def view (v : V) (x : X → Bool) (y : Bit w → Bool) : View :=
  (List.ofFn (fun i => x (S.ext.get v i)),
    List.ofFn (fun i => List.ofFn (fun k => y ⟨S.inner.get v i, k⟩)))

theorem read (v : V) (x : X → Bool) (z : Bit w → Bool) :
    (S.panel w v).view ((bits (S.panel w v).wire).symm (fun i => Sum.elim x z (S.ports w ⟨v, i⟩))) =
      S.view w v x z := by
  simp only [Panel.view, Equiv.apply_symm_apply, view]
  refine Prod.ext (congrArg List.ofFn (funext fun i => ?_))
    (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_)))
  · rw [S.ports_ext w v i]; rfl
  · rw [S.ports_inner w v i j]; rfl

theorem wd_panel [Fintype X] [Fintype E] (v : V) :
    wd (S.panel w v).wire = Fintype.card {x // f x = v} + ∑ e, if g e = v then w e else 0 := by
  rw [Panel.wd_wire]
  change S.ext.count v + (∑ i, w (S.inner.get v i)) = _
  rw [S.ext.count_eq, ← sum_filter, sum_subtype _ (by simp : ∀ e, e ∈ univ.filter (fun e => g e = v) ↔ g e = v) w]
  exact congrArg _ ((S.inner.elem v).sum_comp (fun j => w j.val))

end Side
end Unification.OmegaNetworks.Sphere.Order
end

/-!
# Ordered bundles presented to local concentration

The table label includes any local permutation of its arguments.
The decoder reads only this label, the lengths and directions of
the bundles, and their bits in order. It never reads a remote
vertex name or an exterior wire name.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring Restore Restore.Chain.Frame
open scoped Classical

abbrev BundleReader (F : Type) (a e : ℕ) :=
  B a → (B e → ℕ) → (B e → Bool) → (B e → ℕ → Bool) → F

variable {F : Type} {x y : Wire} (G : Diagram F x y) {a e : ℕ} (read : BundleReader F a e)

structure BundleOrder where
  label : G.V → B a
  width : G.V × B e → ℕ
  dir : G.V × B e → Bool
  place : G.End ≃ Σ j, Fin (width j)
  station : ∀ i, (place i).1.1 = G.station i
  direction : ∀ i, dir (place i).1 = i.isRight
  paired : ∀ i j, (place i).1 = (place j).1 →
    (opposite G i).map (fun t => (place t).1) = (opposite G j).map (fun t => (place t).1)
  aligned : ∀ i, (place (tip G i false)).2.val = (place (tip G i true)).2.val
  sample : ∀ v z, read (label v) (fun j => width (v, j)) (fun j => dir (v, j)) z =
    Transcript.sample (G.table v) (fun i =>
      let t := place (G.portEquiv ⟨v, i⟩)
      z t.1.2 t.2.val)

namespace BundleOrder
variable {G read} (o : BundleOrder G read)

def lane (i : G.End) := (o.place i).1.2
def offset (i : G.End) := (o.place i).2.val

theorem position (i : G.End) : (o.place i).1 = (G.station i, o.lane i) := Prod.ext (o.station i) rfl

theorem fills {s : G.V × B e} {n : ℕ} (hn : n < o.width s) :
    ∃ i, (o.place i).1 = s ∧ o.offset i = n := by
  obtain ⟨i, hi⟩ := o.place.surjective ⟨s, ⟨n, hn⟩⟩
  exact ⟨i, by rw [hi], by rw [offset, hi]⟩

theorem size (v : G.V) (s : B e) : o.width (v, s) ≤ G.arity v := by
  let take (t : Fin (o.width (v, s))) : {i // G.station i = v} :=
    ⟨o.place.symm ⟨(v, s), t⟩, by rw [← o.station, Equiv.apply_symm_apply]⟩
  have inj : Function.Injective take := fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (o.place.symm.injective (congrArg Subtype.val h))).2
  simpa only [Fintype.card_fin, G.degree] using Fintype.card_le_of_injective take inj

def peer (s : G.V × B e) :=
  if h : 0 < o.width s then
    (opposite G (o.place.symm ⟨s, ⟨0, h⟩⟩)).map (fun t => (o.place t).1)
  else none

theorem peer_at (i : G.End) :
    o.peer (o.place i).1 = (opposite G i).map (fun t => (o.place t).1) := by
  rw [peer, dite_eq_left (o.place i).2.pos]
  exact o.paired _ _ (by rw [Equiv.apply_symm_apply])

theorem peer_edge (i : G.E) (b : Bool) :
    o.peer (o.place (tip G i b)).1 = some (o.place (tip G i (!b))).1 := by
  rw [peer_at, opposite_tip]; rfl

theorem width_le {s t : G.V × B e} (h : o.peer s = some t) : o.width s ≤ o.width t := by
  by_contra! hn
  obtain ⟨i, hs, hi⟩ := o.fills hn
  rw [← hs, peer_at] at h
  rcases either i with ⟨j, rfl⟩|⟨j, b, rfl⟩
  · cases j <;> cases h
  rw [opposite_tip, Option.map_some, Option.some.injEq] at h
  have hh : o.offset (tip G j b) = o.offset (tip G j (!b)) := by
    cases b <;> first | exact o.aligned _ | exact (o.aligned _).symm
  have ht := (o.place (tip G j (!b))).2.isLt
  exact (Nat.lt_irrefl _ ((hi.symm.trans hh).trans_lt (ht.trans_eq (congrArg o.width h))))

theorem peer_source {s t : G.V × B e} (h : o.peer s = some t) :
    ∃ i b, (o.place (tip G i b)).1 = s ∧ (o.place (tip G i (!b))).1 = t := by
  have hw : 0 < o.width s := by by_contra he; simp [peer, he] at h
  obtain ⟨i, rfl, _⟩ := o.fills hw
  rcases either i with ⟨j, rfl⟩|⟨j, b, rfl⟩
  · rw [peer_at] at h
    cases j <;> cases h
  exact ⟨j, b, rfl, Option.some.inj ((o.peer_edge j b).symm.trans h)⟩

end BundleOrder
end Unification.OmegaNetworks.Assembly
end

/-! # Identifying entire bundles that close at their own station -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.BundleOrder
open Coloring Restore Restore.Chain.Frame
open scoped Classical
variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)

def turn (v : G.V) (j : B e) : Option (B e) :=
  (o.peer (v, j)).bind fun t => if t.1 = v then some t.2 else none

theorem turn_tip (i : G.E) (b : Bool) :
    o.turn (G.station (tip G i b)) (o.lane (tip G i b)) =
      if G.source i = G.target i then some (o.lane (tip G i (!b))) else none := by
  rw [turn, ← o.position, o.peer_edge, Option.bind_some, o.position]
  cases b <;> simp [station_tip, endpoint, eq_comm]

theorem turn_outer (i : slots x ⊕ slots y) :
    o.turn (G.station (boundaryEnd G i)) (o.lane (boundaryEnd G i)) = none := by
  rw [turn, ← o.position, o.peer_at]
  cases i <;> rfl

theorem loop_tip {v : G.V} (i : G.LocalLoop v) (b : Bool) :
    G.station (tip G i.val b) = v := by
  rw [station_tip, endpoint, i.property.1, i.property.2]
  cases b <;> rfl

theorem loop_turn {v : G.V} (i : G.LocalLoop v) (b : Bool) :
    o.turn v (o.lane (tip G i.val b)) = some (o.lane (tip G i.val (!b))) := by
  simpa only [loop_tip, i.property.1, i.property.2, ite_true] using o.turn_tip i.val b

theorem loop_side {v : G.V} (i : G.LocalLoop v) (b : Bool) :
    o.dir (v, o.lane (tip G i.val b)) = b := by
  simpa only [o.position, loop_tip, side_tip] using o.direction (tip G i.val b)

theorem retain [Field F] (i : G.End) : o.turn (G.station i) (o.lane i) = none ↔ i ∈ Set.range G.embedEnd := by
  constructor
  · intro hi
    rcases either i with ⟨j, rfl⟩|⟨j, b, rfl⟩
    · exact ⟨boundaryEnd G.removeLoops j, by cases j <;> rfl⟩
    · have hj : G.source j ≠ G.target j := by
        intro h
        rw [turn_tip, ite_eq_left h] at hi
        contradiction
      exact ⟨tip G.removeLoops ⟨j, hj⟩ b, by cases b <;> rfl⟩
  · rintro ⟨j, rfl⟩
    rcases either j with ⟨k, rfl⟩|⟨k, b, rfl⟩
    · rw [show G.embedEnd (boundaryEnd G.removeLoops k) = boundaryEnd G k by cases k <;> rfl,
        turn_outer]
    · rw [show G.embedEnd (tip G.removeLoops k b) = tip G k.val b by cases b <;> rfl, turn_tip,
        ite_eq_right k.property]

end Unification.OmegaNetworks.Assembly.BundleOrder
end

/-! # A source-side bit for every local self-loop -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.BundleOrder

open Coloring Restore Restore.Chain.Frame
open scoped Classical

variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)

abbrev Closed (width : B e → ℕ) (dir : B e → Bool) (turn : B e → Option (B e)) :=
  {j : Σ i, Fin (width i) // dir j.1 = false ∧ turn j.1 ≠ none}

abbrev loops (v : G.V) :=
  Closed (fun j => o.width (v, j)) (fun j => o.dir (v, j)) (o.turn v)

private def sourceBit (v : G.V) (i : G.LocalLoop v) : o.loops v :=
  let t := tip G i.val false
  ⟨⟨o.lane t, ⟨o.offset t, by
    have h := (o.place t).2.isLt
    change o.offset t < o.width (o.place t).1 at h
    simpa only [o.position, t, loop_tip] using h⟩⟩,
    o.loop_side i false, by simp [t, o.loop_turn]⟩

private theorem sourceBit_bijective (v : G.V) : Function.Bijective (o.sourceBit v) := by
  constructor
  · intro i j h
    have hl : o.lane (tip G i.val false) = o.lane (tip G j.val false) :=
      congrArg (fun b => b.val.1) h
    have hn : o.offset (tip G i.val false) = o.offset (tip G j.val false) :=
      congrArg (fun b => b.val.2.val) h
    have hp : (o.place (tip G i.val false)).1 = (o.place (tip G j.val false)).1 := by
      simp only [o.position, loop_tip, hl]
    have he := o.place.injective (Sigma.ext hp ((Fin.heq_ext_iff (congrArg o.width hp)).mpr hn))
    exact Subtype.ext (tip_inj he).1
  · rintro ⟨⟨l, n⟩, hd, ht⟩
    obtain ⟨i, hi, hn⟩ := o.fills n.isLt
    have hv : G.station i = v := (o.station i).symm.trans (congrArg Prod.fst hi)
    have hl : o.lane i = l := congrArg Prod.snd hi
    have hs : i.isRight = false := by rw [← o.direction, hi]; exact hd
    have hc : o.turn (G.station i) (o.lane i) ≠ none := by rw [hv, hl]; exact ht
    rcases either i with ⟨r, rfl⟩|⟨r, b, rfl⟩
    · exact (hc (o.turn_outer r)).elim
    have hb : b = false := (side_tip r b).symm.trans hs
    subst b
    have hr : G.source r = G.target r := by
      by_contra h
      exact hc (by rw [turn_tip, ite_eq_right h])
    let j : G.LocalLoop v := ⟨r, hv, hr.symm.trans hv⟩
    refine ⟨j, Subtype.ext ?_⟩
    exact Sigma.ext hl ((Fin.heq_ext_iff (congrArg (fun t => o.width (v, t)) hl)).mpr hn)

/-- Index each bit summed by loop contraction by its outgoing lane and offset. -/
def loopBits (v : G.V) : G.LocalLoop v ≃ o.loops v :=
  Equiv.ofBijective (o.sourceBit v) (o.sourceBit_bijective v)

theorem loopBits_lane (v : G.V) (i : G.LocalLoop v) :
    (o.loopBits v i).val.1 = o.lane (tip G i.val false) := rfl

theorem loopBits_offset (v : G.V) (i : G.LocalLoop v) :
    (o.loopBits v i).val.2.val = o.offset (tip G i.val false) := rfl

end Unification.OmegaNetworks.Assembly.BundleOrder
end

/-! # Placement of the wire ends surviving local loop contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.BundleOrder
open Coloring Restore Restore.Chain.Frame

variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)

/-- Removing loops either retains an entire bundle or empties it. -/
def keepWidth (p : G.V × B e) := if o.turn p.1 p.2 = none then o.width p else 0

variable [Field F]

private def keepPlace (i : G.removeLoops.End) : Σ p, Fin (o.keepWidth p) :=
  let t := o.place (G.embedEnd i)
  ⟨t.1, ⟨t.2.val, by
    have h : o.turn t.1.1 t.1.2 = none := by
      rw [show t.1.1 = G.station (G.embedEnd i) from o.station _]
      exact (o.retain _).mpr ⟨i, rfl⟩
    rw [keepWidth, ite_eq_left h]
    exact t.2.isLt⟩⟩

private theorem keepPlace_bijective : Function.Bijective o.keepPlace := by
  constructor
  · intro i j he
    have hp := congrArg Sigma.fst he
    change (o.place (G.embedEnd i)).1 = (o.place (G.embedEnd j)).1 at hp
    have hn : (o.place (G.embedEnd i)).2.val = (o.place (G.embedEnd j)).2.val :=
      congrArg (fun t => t.2.val) he
    exact G.embedEnd.injective (o.place.injective
      (Sigma.ext hp ((Fin.heq_ext_iff (congrArg o.width hp)).mpr hn)))
  · rintro ⟨p, n⟩
    have h : o.turn p.1 p.2 = none := by
      by_contra ht
      have := n.pos
      simp [keepWidth, ht] at this
    obtain ⟨i, hi, hn⟩ := o.fills (show n.val < o.width p by simpa [keepWidth, h] using n.isLt)
    have ht : o.turn (G.station i) (o.lane i) = none := by
      rw [← hi, o.position] at h
      exact h
    obtain ⟨j, rfl⟩ := (o.retain i).mp ht
    exact ⟨j, Sigma.ext hi ((Fin.heq_ext_iff (congrArg o.keepWidth hi)).mpr hn)⟩

/-- Surviving ends retain their entire position, including the bit offset. -/
def keep : G.removeLoops.End ≃ Σ p, Fin (o.keepWidth p) :=
  Equiv.ofBijective o.keepPlace o.keepPlace_bijective

theorem keep_pos (i : G.removeLoops.End) : (o.keep i).1 = (o.place (G.embedEnd i)).1 := rfl

theorem keep_offset (i : G.removeLoops.End) :
    (o.keep i).2.val = (o.place (G.embedEnd i)).2.val := rfl

theorem keep_station (i : G.removeLoops.End) : (o.keep i).1.1 = G.removeLoops.station i :=
  (o.station _).trans (G.station_embedEnd i)

theorem keep_direction (i : G.removeLoops.End) : o.dir (o.keep i).1 = i.isRight := by
  rw [keep_pos, o.direction]
  cases i <;> rfl

theorem keep_paired (i j : G.removeLoops.End) (he : (o.keep i).1 = (o.keep j).1) :
    (opposite G.removeLoops i).map (fun t => (o.keep t).1) =
      (opposite G.removeLoops j).map (fun t => (o.keep t).1) := by
  have hm (q : G.removeLoops.End) : (opposite G.removeLoops q).map (fun t => (o.keep t).1) =
      (opposite G (G.embedEnd q)).map (fun t => (o.place t).1) := by
    rcases q with (q|q)|(q|q) <;> rfl
  rw [hm, hm]
  exact o.paired _ _ he

theorem keep_aligned (i : G.removeLoops.E) :
    (o.keep (tip G.removeLoops i false)).2.val = (o.keep (tip G.removeLoops i true)).2.val :=
  o.aligned i.val

end Unification.OmegaNetworks.Assembly.BundleOrder
end

/-! # Local table values after contracting self-loops -/

noncomputable section
namespace Unification.OmegaNetworks.Diagram

open Assembly.Restore
open scoped Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b) [Field F]

private def extendSide {I : Type} (v : G.V) (x : I ⊕ G.removeLoops.E → Bool)
    (z : G.LocalLoop v → Bool) : I ⊕ G.E → Bool
  | .inl i => x (.inl i)
  | .inr e => if h : G.source e ≠ G.target e then x (.inr ⟨e, h⟩)
    else if hv : G.source e = v ∧ G.target e = v then z ⟨e, hv⟩ else false

private theorem weight_remove (v : G.V) (x : slots a ⊕ G.removeLoops.E → Bool)
    (y : slots b ⊕ G.removeLoops.E → Bool) :
    G.removeLoops.weight v x y = ∑ z : G.LocalLoop v → Bool,
      G.weight v (G.extendSide v x z) (G.extendSide v y z) := by
  unfold removeLoops
  rw [weight_ofLocal]
  · rfl
  · intro w x₁ y₁ x₂ y₂ hx hy
    change (∑ z : G.LocalLoop w → Bool, G.weight w (G.extendSide w x₁ z) (G.extendSide w y₁ z)) =
      ∑ z : G.LocalLoop w → Bool, G.weight w (G.extendSide w x₂ z) (G.extendSide w y₂ z)
    apply Finset.sum_congr rfl
    intro z _
    apply G.local_weight
    · rintro (p|e) hp
      · exact hx (.inl p) hp
      · by_cases h : G.source e ≠ G.target e
        · simpa only [extendSide, dite_eq_left h] using hx (.inr ⟨e, h⟩) hp
        · simp only [extendSide, dite_eq_right h]
    · rintro (p|e) hp
      · exact hy (.inl p) hp
      · by_cases h : G.source e ≠ G.target e
        · simpa only [extendSide, dite_eq_left h] using hy (.inr ⟨e, h⟩) hp
        · simp only [extendSide, dite_eq_right h]

/-- Values on ports at other stations are immaterial. The two ends of
each removed loop share one summation bit. -/
theorem loopTable (v : G.V) (x : G.removeLoops.End → Bool)
    (y : (G.LocalLoop v → Bool) → G.End → Bool)
    (retained : ∀ z p, G.removeLoops.station p = v → y z (G.embedEnd p) = x p)
    (removed : ∀ z (e : G.LocalLoop v) d, y z (tip G e.val d) = z e) :
    Transcript.sample (G.removeLoops.table v) (fun p => x (G.removeLoops.portEquiv ⟨v, p⟩)) =
      ∑ z, Transcript.sample (G.table v) (fun p => y z (G.portEquiv ⟨v, p⟩)) := by
  change G.removeLoops.weight v (x ∘ Sum.inl) (x ∘ Sum.inr) =
    ∑ z, G.weight v (y z ∘ Sum.inl) (y z ∘ Sum.inr)
  rw [weight_remove]
  apply Finset.sum_congr rfl
  intro z _
  apply G.local_weight
  · rintro (p|e) hp
    · exact (retained z (.inl (.inl p)) hp).symm
    · by_cases h : G.source e ≠ G.target e
      · rw [extendSide, dite_eq_left h]
        exact (retained z (.inl (.inr ⟨e, h⟩)) hp).symm
      · have hv : G.source e = v ∧ G.target e = v := ⟨hp, (not_ne_iff.mp h).symm.trans hp⟩
        rw [extendSide, dite_eq_right h, dite_eq_left hv]
        exact (removed z ⟨e, hv⟩ false).symm
  · rintro (p|e) hp
    · exact (retained z (.inr (.inl p)) hp).symm
    · by_cases h : G.source e ≠ G.target e
      · rw [extendSide, dite_eq_left h]
        exact (retained z (.inr (.inr ⟨e, h⟩)) hp).symm
      · have hv : G.source e = v ∧ G.target e = v := ⟨(not_ne_iff.mp h).trans hp, hp⟩
        rw [extendSide, dite_eq_right h, dite_eq_left hv]
        exact (removed z ⟨e, hv⟩ true).symm

end Unification.OmegaNetworks.Diagram
end

/-! # Restricting an ordered bundle presentation to positive-arity stations -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.BundleOrder

open Coloring Restore Restore.Chain.Frame

variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)

private def forget : G.prune.V × B e ↪ G.V × B e :=
  (Function.Embedding.subtype _).prodMap (Function.Embedding.refl _)

/-- An inhabited bundle already has a positive-arity owner. -/
private def prunePosition : (Σ j, Fin (o.width j)) ≃ (Σ j : G.prune.V × B e, Fin (o.width (forget j))) where
  toFun t := ⟨(⟨t.1.1, t.2.pos.trans_le (o.size _ _)⟩, t.1.2), t.2⟩
  invFun t := ⟨forget t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Scalar stations have no wire ends. All remaining labels, lanes and offsets stay fixed. -/
def prune : BundleOrder G.prune read where
  label v := o.label v.val
  width j := o.width (forget j)
  dir j := o.dir (forget j)
  place := o.place.trans o.prunePosition
  station i := by
    apply Subtype.ext
    cases i <;> exact o.station _
  direction i := o.direction i
  paired i j h := by
    apply (Option.map_injective (forget (G := G) (e := e)).injective)
    have he (t : G.End) : opposite G.prune t = opposite G t := by
      rcases t with (t|t)|(t|t) <;> rfl
    rw [Option.map_map, Option.map_map, he, he]
    exact o.paired i j (congrArg forget h)
  aligned i := o.aligned i
  sample v z := by
    refine (o.sample v.val z).trans ?_
    apply congrArg (Transcript.sample (G.table v.val))
    funext i
    cases i <;> rfl

@[simp] theorem prune_label (v : G.prune.V) : o.prune.label v = o.label v.val := rfl

@[simp] theorem prune_width (v : G.prune.V) (j : B e) :
    o.prune.width (v, j) = o.width (v.val, j) := rfl

@[simp] theorem prune_dir (v : G.prune.V) (j : B e) :
    o.prune.dir (v, j) = o.dir (v.val, j) := rfl

@[simp] theorem prune_lane (i : G.End) : o.prune.lane i = o.lane i := rfl

@[simp] theorem prune_offset (i : G.End) : o.prune.offset i = o.offset i := rfl

end Unification.OmegaNetworks.Assembly.BundleOrder
end
