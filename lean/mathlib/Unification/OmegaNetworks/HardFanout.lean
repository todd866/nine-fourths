-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardBoard
import Unification.OmegaNetworks.HardTerminal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt

/-! # Retaining station identities when reducing a raw diagram -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds
open Finset Packing
open scoped Classical

/-- Data and size bounds for a diagram that may have loops or scalar stations. -/
structure Raw (F : Type) (x y : Wire) (h D T g : ℕ) (W : ℝ) where
  V : Type
  [fv : Fintype V]
  diagram : Diagram F x y
  place : diagram.V → V × Cell h
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  degree : ∀ v, (adj v).card ≤ g
  edge : ∀ e, let q := place (diagram.source e)
    let p := place (diagram.target e)
    p.2 = q.2 ∧ (p.1 = q.1 ∨ p.1 ∈ adj q.1)
  mobile : diagram.V → Prop
  ext : ∀ q, ¬mobile (portEnd diagram q)
  occupied : (univ.image place).card * D * T ≤ W
  immobile : Fintype.card {v // ¬mobile v} * D * T ≤ W
  count : ∀ p, Fintype.card {v // place v = p} ≤ 100 * D
  mass : ∀ p, push place (fun v => (diagram.arity v : ℝ)) p ≤ 100 * (D : ℝ) * T
  squares : (∑ v, (diagram.arity v : ℝ) ^ 2) ≤ W * T

attribute [instance] Raw.fv

namespace Raw

variable {F : Type} {x y : Wire} {h D T g : ℕ} {W : ℝ}
    (Q : Raw F x y h D T g W)

theorem arity (v : Q.diagram.V) : Q.diagram.arity v ≤ 100 * D * T := by
  have hb : (Q.diagram.arity v : ℝ) ≤ 100 * D * T := by
    refine le_trans ?_ (Q.mass (Q.place v))
    unfold Packing.push
    simpa using single_le_sum (s := univ)
      (f := fun w => if Q.place w = Q.place v then (Q.diagram.arity w : ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ v)
  exact_mod_cast hb

private theorem sum_subtype_bound {V : Type} [Fintype V] {p : V → Prop} [DecidablePred p]
    (f : Subtype p → ℝ) (g : V → ℝ) (h : ∀ i, f i ≤ g i.val) (hn : ∀ i, 0 ≤ g i) :
    ∑ i, f i ≤ ∑ i, g i := calc
  _ ≤ ∑ i : Subtype p, g i.val := sum_le_sum fun i _ => h i
  _ = ∑ i ∈ univ.filter p, g i := (sum_subtype _ (fun _ => mem_filter_univ _) _).symm
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hn i

variable [Field F]

/-- Contract loops and discard scalar stations. A surviving station is indexed
by its original name together with a proof of positive residual arity. -/
def reduced : Input F x y h D T 1 g W where
  V := Q.V
  diagram := Q.diagram.removeLoops.prune
  place v := Q.place v.val
  adj := Q.adj
  sym := Q.sym
  degree := Q.degree
  edge e := Q.edge e.val
  loopless e he := Q.diagram.removeLoops_loopless e (congrArg Subtype.val he)
  positive v := v.property
  width _ _ := one_dvd _
  mobile v := Q.mobile v.val
  ext i := by
    have hi := Q.ext i
    cases i <;> exact hi
  occupied := by
    refine le_trans ?_ Q.occupied
    gcongr
    intro p hp
    obtain ⟨v, _, rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (mem_univ v.val)
  immobile := by
    refine le_trans ?_ Q.immobile
    gcongr
    apply Fintype.card_le_of_injective
      (fun v : {v : Q.diagram.removeLoops.prune.V // ¬Q.mobile v.val} =>
        (⟨v.val.val, v.property⟩ : {v // ¬Q.mobile v}))
    intro v w hw
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {v // ¬Q.mobile v} => z.val) hw))
  count p := by
    refine le_trans ?_ (Q.count p)
    apply Fintype.card_le_of_injective
      (fun v : {v : Q.diagram.removeLoops.prune.V // Q.place v.val = p} =>
        (⟨v.val.val, v.property⟩ : {v // Q.place v = p}))
    intro v w hw
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {v // Q.place v = p} => z.val) hw))
  mass p := by
    refine le_trans ?_ (Q.mass p)
    unfold push
    apply @sum_subtype_bound Q.diagram.V _ (fun v => 0 < Q.diagram.removeLoops.arity v)
      (fun v => Nat.decLt 0 (Q.diagram.removeLoops.arity v))
    · intro v
      by_cases hv : Q.place v.val = p
      · simp only [ite_eq_left hv]
        exact Nat.cast_le.mpr (Q.diagram.arity_removeLoops v.val)
      · simp only [ite_eq_right hv, le_refl]
    · intro v
      split_ifs <;> positivity
  squares := by
    refine le_trans ?_ Q.squares
    apply @sum_subtype_bound Q.diagram.V _ (fun v => 0 < Q.diagram.removeLoops.arity v)
      (fun v => Nat.decLt 0 (Q.diagram.removeLoops.arity v))
    · intro v
      exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Q.diagram.arity_removeLoops v.val)) _
    · intro v
      positivity

theorem portEnd_reduced (i : slots x ⊕ slots y) :
    (portEnd Q.reduced.diagram i).val = portEnd Q.diagram i := by
  cases i <;> rfl

/-- The discarded scalar factor is allowed to vanish. -/
theorem eval_reduced : ∃ c : F, ∀ a b,
    c * Q.reduced.diagram.eval a b = Q.diagram.eval a b := by
  obtain ⟨c, hc⟩ := Q.diagram.removeLoops.eval_prune
  exact ⟨c, fun a b => (hc a b).trans (congrFun (congrFun Q.diagram.eval_removeLoops a) b)⟩

end Raw

variable {F : Type} [Field F] {x y : Wire} {V : Type} [Fintype V]
  {h D T g : ℕ} {W : ℝ}

/-- Prepare an input without adding stations. Self-loops contribute
to their own tables, and all scalar-only stations contribute one
common factor. Every exposed wire stays in its original cell. -/
theorem input_of_diagram (G : Diagram F x y) (place : G.V → V × Cell h)
    (adj : V → Finset V) (sym : ∀ v w, w ∈ adj v → v ∈ adj w)
    (degree : ∀ v, (adj v).card ≤ g)
    (edge : ∀ e, let q := place (G.source e); let p := place (G.target e)
      p.2 = q.2 ∧ (p.1 = q.1 ∨ p.1 ∈ adj q.1))
    (mobile : G.V → Prop) (ext : ∀ q, ¬mobile (portEnd G q))
    (occupied : ((univ.image place).card : ℝ) * D * T ≤ W)
    (immobile : (Fintype.card {v // ¬mobile v} : ℝ) * D * T ≤ W)
    (count : ∀ p, Fintype.card {v // place v = p} ≤ 100 * D)
    (mass : ∀ p, push place (fun v => (G.arity v : ℝ)) p ≤ 100 * (D : ℝ) * T)
    (squares : (∑ v, (G.arity v : ℝ) ^ 2) ≤ W * T) :
    ∃ (P : Input F x y h D T 1 g W) (name : P.V ≃ V) (scalar : F),
      (∀ a b, scalar * P.diagram.eval a b = G.eval a b) ∧
      (∀ q, let r := P.place (portEnd P.diagram q)
        (name r.1, r.2) = place (portEnd G q)) := by
  let Q : Raw F x y h D T g W :=
    ⟨V, G, place, adj, sym, degree, edge, mobile, ext, occupied, immobile, count, mass, squares⟩
  obtain ⟨c, hc⟩ := Q.eval_reduced
  refine ⟨Q.reduced, Equiv.refl _, c, hc, ?_⟩
  intro i
  exact congrArg Q.place (Q.portEnd_reduced i)

end Unification.OmegaNetworks.Rounds
end

/-! # Preparing the parallel bundles for local concentration -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g : ℕ} {W : ℝ}

private def residents (P : Input F x y h D T R g W) (p : P.V × Cell h) : Finset P.diagram.V :=
  univ.filter fun v => P.place v = p

private theorem resident_count (P : Input F x y h D T R g W) (p : P.V × Cell h) :
    (P.residents p).card ≤ 100 * D := by
  simpa only [residents, Fintype.card_subtype] using P.count p

private theorem station_count (P : Input F x y h D T R g W) :
    Fintype.card P.diagram.V ≤ (univ.image P.place).card * (100 * D) := by
  classical
  let cells := univ.image P.place
  have sub : (univ : Finset P.diagram.V) ⊆ cells.biUnion P.residents := fun v _ =>
    mem_biUnion.mpr ⟨P.place v, mem_image_of_mem _ (mem_univ _), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  calc
    _ = (univ : Finset P.diagram.V).card := (card_univ).symm
    _ ≤ (cells.biUnion P.residents).card := card_le_card sub
    _ ≤ ∑ p ∈ cells, (P.residents p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ cells, 100 * D := sum_le_sum fun p _ => P.resident_count p
    _ = _ := by simp [cells]

private theorem neighbors (P : Input F x y h D T R g W) (v : P.diagram.V) :
    Fintype.card {w // 0 < P.diagram.width v w ∨ 0 < P.diagram.width w v} ≤ (g + 1) * (100 * D) := by
  classical
  let sites := insert (P.place v).1 (P.adj (P.place v).1)
  let cells := sites.image (fun s => (s, (P.place v).2))
  let N := univ.filter fun w => 0 < P.diagram.width v w ∨ 0 < P.diagram.width w v
  have live (w) (hw : w ∈ N) : (P.place w).2 = (P.place v).2 ∧ (P.place w).1 ∈ sites := by
    rcases (mem_filter.mp hw).2 with hv | hv
    · obtain ⟨e⟩ := Fintype.card_pos_iff.mp hv
      have he := P.edge e.val
      dsimp only at he
      rw [e.2.1, e.2.2] at he
      exact ⟨he.1, mem_insert.mpr he.2⟩
    · obtain ⟨e⟩ := Fintype.card_pos_iff.mp hv
      have he := P.edge e.val
      dsimp only at he
      rw [e.2.1, e.2.2] at he
      exact ⟨he.1.symm, mem_insert.mpr (he.2.imp Eq.symm (fun hh => P.sym _ _ hh))⟩
  have sub : N ⊆ cells.biUnion P.residents := by
    intro w hw
    obtain ⟨h₁, h₂⟩ := live w hw
    refine mem_biUnion.mpr ⟨P.place w, ?_, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact mem_image.mpr ⟨(P.place w).1, h₂, Prod.ext rfl h₁.symm⟩
  have cnt : cells.card ≤ g + 1 :=
    card_image_le.trans ((card_insert_le _ _).trans (Nat.add_le_add_right (P.degree _) _))
  calc
    _ = N.card := Fintype.card_subtype _
    _ ≤ (cells.biUnion P.residents).card := card_le_card sub
    _ ≤ ∑ p ∈ cells, (P.residents p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ cells, 100 * D := sum_le_sum fun p _ => P.resident_count p
    _ = cells.card * (100 * D) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ cnt

variable [Field F]

private theorem packet_arity (P : Input F x y h D T R g W) (r : ℕ)
    (hD : 400 * (g + 1) ≤ D) (hr : r * D ^ 2 ≤ 2 * T) (v : P.diagram.V) :
    (P.diagram.pad r).arity v ≤ P.diagram.arity v + T := by
  have addBound : 2 * r * ((g + 1) * (100 * D)) ≤ T := by
    have hb : 2 * (2 * r * ((g + 1) * (100 * D))) ≤ 2 * T := calc
      _ = (400 * (g + 1)) * (r * D) := by ring
      _ ≤ D * (r * D) := Nat.mul_le_mul_right _ hD
      _ = r * D ^ 2 := by ring
      _ ≤ _ := hr
    exact Nat.le_of_mul_le_mul_left hb (by decide)
  exact (P.diagram.arity_pad r v).trans
    (Nat.add_le_add_left ((Nat.mul_le_mul_left _ (P.neighbors v)).trans addBound) _)

/-- Pad each nonempty ordered bundle by zero bits. This retains the
original stations and exterior ports. Doubling the width scale and
multiplying the mass budget by 101 pays for the extra bits. -/
def packetize (P : Input F x y h D T R g W) (r : ℕ) (hr₀ : 0 < r)
    (hD : 400 * (g + 1) ≤ D) (hr : r * D ^ 2 ≤ 2 * T) :
    Input F x y h D (2 * T) r g (101 * W) := by
  classical
  have hW : 0 ≤ W := (by positivity : (0 : ℝ) ≤ (univ.image P.place).card * D * T).trans P.occupied
  have arity (v : P.diagram.V) : ((P.diagram.pad r).arity v : ℝ) ≤ (P.diagram.arity v : ℝ) + T := by
    exact_mod_cast P.packet_arity r hD hr v
  refine ⟨P.V, P.diagram.pad r, P.place, P.adj, P.sym, P.degree, ?_, ?_, ?_, ?_, P.mobile,
    ?_, ?_, ?_, P.count, ?_, ?_, P.ranks⟩
  · intro e
    obtain ⟨e', hs, ht⟩ := P.diagram.contact_pad r e
    simpa only [hs, ht] using P.edge e'
  · intro e
    obtain ⟨e', hs, ht⟩ := P.diagram.contact_pad r e
    simpa only [hs, ht] using P.loopless e'
  · intro v
    exact (P.positive v).trans_le (P.diagram.arity_le_pad r v)
  · exact fun v w => P.diagram.divisible_pad hr₀ v w
  · rintro (q|q)
    · exact P.ext (.inl q)
    · exact P.ext (.inr q)
  · push_cast
    nlinarith only [P.occupied, hW]
  · push_cast
    nlinarith only [P.immobile, hW]
  · intro p
    have hcount : ((P.residents p).card : ℝ) ≤ 100 * (D : ℝ) := by exact_mod_cast P.resident_count p
    calc
      _ ≤ push P.place (fun v => (P.diagram.arity v : ℝ) + T) p := push_le_push P.place arity _
      _ = push P.place (fun v => P.diagram.arity v) p + (P.residents p).card * (T : ℝ) := by
        simp only [push, residents, ← sum_filter, sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ 100 * (D : ℝ) * T + 100 * (D : ℝ) * T :=
        add_le_add (P.mass p) (mul_le_mul_of_nonneg_right hcount (by positivity))
      _ = _ := by push_cast; ring
  · have hn : (Fintype.card P.diagram.V : ℝ) * T ≤ 100 * W := calc
      _ ≤ (((univ.image P.place).card : ℝ) * (100 * D)) * T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast P.station_count) (by positivity)
      _ = 100 * ((univ.image P.place).card * (D : ℝ) * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left P.occupied (by norm_num)
    have hs (v : P.diagram.V) :
        ((P.diagram.pad r).arity v : ℝ) ^ 2 ≤ 2 * (P.diagram.arity v : ℝ) ^ 2 + 2 * (T : ℝ) ^ 2 := calc
      _ ≤ ((P.diagram.arity v : ℝ) + T) ^ 2 := pow_le_pow_left₀ (by positivity) (arity v) _
      _ ≤ _ := by nlinarith only [sq_nonneg ((P.diagram.arity v : ℝ) - T)]
    have hw := sum_le_sum (s:=univ) fun v _ => hs v
    calc
      _ ≤ 2 * (∑ v, (P.diagram.arity v : ℝ) ^ 2)+
          (Fintype.card P.diagram.V : ℝ) * (2 * (T : ℝ) ^ 2) := by
        have hsums : (∑ v, ((P.diagram.pad r).arity v : ℝ) ^ 2) ≤
            2 * (∑ v, (P.diagram.arity v : ℝ) ^ 2) + 2 * ((Fintype.card P.diagram.V : ℝ) * (T : ℝ) ^ 2) := by
          simpa only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] using hw
        exact hsums.trans_eq (by ring)
      _ ≤ (101 * W) * ((2 * T : ℕ) : ℝ) := by
        push_cast
        nlinarith only [P.squares, mul_le_mul_of_nonneg_right hn (show (0 : ℝ) ≤ T by positivity)]

theorem packetize_eval (P : Input F x y h D T R g W) (r : ℕ) (hr₀ : 0 < r)
    (hD : 400 * (g + 1) ≤ D) (hr : r * D ^ 2 ≤ 2 * T) :
    (P.packetize r hr₀ hD hr).diagram.eval = P.diagram.eval :=
  P.diagram.eval_pad r

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Extending the geometric concentration estimates to arbitrary scales -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds

open Finset Filter Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u C ℓ : ℕ} {W : ℝ}

private theorem pad_bounds (hD : 0 < D) :
    D ≤ 2 ^ Nat.clog 2 D ∧ 2 ^ Nat.clog 2 D ≤ 2 * D :=
  ⟨Nat.le_pow_clog (by decide) D, Transcript.pow_clog_le_twice hD⟩

private theorem pad_power (hD : 2 ≤ D) (j : ℕ) :
    ((2 : ℕ) ^ Nat.clog 2 D) ^ j ≤ D ^ (2 * j) := by
  have hd : (2 : ℕ) ^ Nat.clog 2 D ≤ D ^ 2 := (pad_bounds (by omega : 0 < D)).2.trans
    (by rw [pow_two]; exact Nat.mul_le_mul_right _ hD)
  exact (Nat.pow_le_pow_left hd _).trans_eq (pow_mul ..).symm

def Input.round_up (P : Input F x y h D T R g W) (hD : 0 < D) :
    Input F x y h (2 ^ Nat.clog 2 D) T R g (2 * W) := by
  have low := (pad_bounds hD).1
  have high := (pad_bounds hD).2
  have low' : (D : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 D := by exact_mod_cast low
  have high' : (2 : ℝ) ^ Nat.clog 2 D ≤ 2 * (D : ℝ) := by exact_mod_cast high
  have hW : 0 ≤ W := (by positivity : (0 : ℝ) ≤ (univ.image P.place).card * D * T).trans P.occupied
  refine ⟨P.V, P.diagram, P.place, P.adj, P.sym, P.degree, P.edge, P.loopless, P.positive, P.width,
    P.mobile, P.ext, ?_, ?_, ?_, ?_, ?_, P.ranks⟩
  · have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high'
      (by positivity : (0 : ℝ) ≤ (univ.image P.place).card)) (show (0 : ℝ) ≤ T by positivity)
    calc
      _ ≤ ((univ.image P.place).card : ℝ) * (2 * D) * T := by exact_mod_cast hx
      _ = 2 * ((univ.image P.place).card * D * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left P.occupied (by norm_num)
  · have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high'
      (by positivity : (0 : ℝ) ≤ Fintype.card {v // ¬P.mobile v})) (show (0 : ℝ) ≤ T by positivity)
    calc
      _ ≤ (Fintype.card {v // ¬P.mobile v} : ℝ) * (2 * D) * T := by exact_mod_cast hx
      _ = 2 * (Fintype.card {v // ¬P.mobile v} * D * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left P.immobile (by norm_num)
  · exact fun p => (P.count p).trans (Nat.mul_le_mul_left _ low)
  · intro p
    refine (P.mass p).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low' (by norm_num)) (by positivity)
  · refine P.squares.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem Concentrated.of_round_up (P : Input F x y h D T R g W) {Q : LocalTerm F x y h u}
    (hD : 2 ≤ D) (hc : Concentrated (P.round_up (by omega)) Q C (Nat.clog 2 D) ℓ) :
    Concentrated P Q (2 * C) (Nat.clog 2 D) ℓ := by
  obtain ⟨low, high⟩ := pad_bounds (by omega : 0 < D)
  have low' : (D : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 D := by exact_mod_cast low
  have high' : (2 : ℝ) ^ Nat.clog 2 D ≤ 2 * (D : ℝ) := by exact_mod_cast high
  have powD := pad_power hD C
  refine ⟨hc.cells.trans (Nat.mul_le_mul_right _ powD), ?_, fun v => (hc.fullDegree v).trans powD,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v => (hc.coreDegree v).trans (by omega)
  · calc
      _ ≤ (Fintype.card Q.freeze.Fixed : ℝ) * (2 : ℝ) ^ Nat.clog 2 D * T := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low' (by positivity)) (by positivity)
      _ ≤ C * (2 * W) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc.frozenCount
      _ = _ := by push_cast; ring
  · intro v
    have hv := hc.frozenMax v
    push_cast at hv ⊢
    exact hv.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high'
      (by positivity)) (by positivity)).trans_eq (by ring))
  · exact hc.frozenSquare.trans_eq (by push_cast; ring)
  · intro v
    have nonneg : 0 ≤ Q.charge v.val := (Nat.cast_nonneg _).trans (Q.cover v.val)
    have hx : (D : ℝ) ^ ℓ ≤ ((2 : ℝ) ^ Nat.clog 2 D) ^ ℓ := pow_le_pow_left₀ (by positivity) low' _
    exact (mul_le_mul_of_nonneg_left hx nonneg).trans (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc.coreMax v)
  · exact hc.coreSum.trans_eq (by push_cast; ring)

theorem LocalExpansion.of_round_up [Field F] (P : Input F x y h D T R g W) {A : ℕ}
    (hD : 2 ≤ D) (hc : LocalExpansion (P.round_up (by omega)) u C (Nat.clog 2 D) ℓ A) :
    LocalExpansion P u (2 * C) (Nat.clog 2 D) ℓ A := by
  obtain ⟨I, _, Q, c, size, eval, geo⟩ := hc
  exact ⟨I, inferInstance, Q, c, size, eval, fun i => Concentrated.of_round_up P hD (geo i)⟩

/-- Taking an integral quotient loses at most a factor of two. -/
theorem floor_units {B T : ℕ} (hB : 0 < B) (ht : B ≤ T) :
    let u := T / B
    0 < u ∧ u * B ≤ T ∧ T ≤ 2 * u * B := by
  let u := T / B
  have hu : 0 < u := by
    change 1 ≤ T / B
    exact (Nat.le_div_iff_mul_le hB).mpr (by simpa using ht)
  have hupper : T ≤ (u + 1) * B := calc
    _ = T % B + B * u := (Nat.mod_add_div ..).symm
    _ ≤ B + B * u := Nat.add_le_add_right (Nat.mod_lt _ hB).le _
    _ = _ := by ring
  refine ⟨hu, Nat.div_mul_le_self .., hupper.trans (Nat.mul_le_mul_right _ (by omega))⟩

private theorem unit_bound {D T C : ℕ} (hD : 2 ≤ D)
    (ht : ((2 : ℕ) ^ Nat.clog 2 D) ^ C ≤ T) :
    ∃ u : ℕ, 0 < u ∧ u * ((2 : ℕ) ^ Nat.clog 2 D) ^ C ≤ T ∧ T ≤ u * D ^ (2 * C + 1) := by
  let B := ((2 : ℕ) ^ Nat.clog 2 D) ^ C
  let u := T / B
  obtain ⟨hu, lower, upper⟩ := floor_units (B:=B) (by unfold B; positivity) ht
  have last : 2 * B ≤ D ^ (2 * C + 1) := by
    rw [pow_succ]
    exact (Nat.mul_le_mul hD (pad_power hD C)).trans_eq (mul_comm ..)
  refine ⟨u, hu, lower, upper.trans ?_⟩
  calc
    _ = u * (2 * B) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ last

/-- The geometric expansion for all sufficiently large integral D.
The positive bundle floor is at least `T / D^(2*C+1)`. -/
theorem LocalLaw.arbitrary {k : Type} [Field k] {ℓ : ℕ} (law : LocalLaw k ℓ) (g : ℕ) (hg : 0 < g) :
    ∃ C : ℕ, ∀ᶠ D : ℕ in atTop, ∃ (A : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra k L),
      ∀ᶠ T : ℕ in atTop, ∃ R u : ℕ, 0 < R ∧ R * D ^ 2 ≤ T ∧ 0 < u ∧ T ≤ u * D ^ (2 * C + 1) ∧
        ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K),
          A * (1 + T) ^ A ≤ Fintype.card K →
          ∀ (x y : Wire) (h : ℕ) (W : ℝ) (P : Input K x y h D T R g W),
            LocalExpansion P u (2 * C) (Nat.clog 2 D) ℓ A := by
  obtain ⟨C, hC⟩ := law g hg
  obtain ⟨j, hj⟩ := eventually_atTop.mp hC
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((2 : ℕ) ^ j)] with D hD hd
  have hpos : 0 < D := by omega
  have hlog : j ≤ Nat.clog 2 D :=
    (Nat.pow_le_pow_iff_right (by decide)).mp (hd.trans (pad_bounds hpos).1)
  obtain ⟨A, L, _, _, _, hT⟩ := hj _ hlog
  refine ⟨A, L, inferInstance, inferInstance, inferInstance, ?_⟩
  filter_upwards [hT, eventually_ge_atTop (((2 : ℕ) ^ Nat.clog 2 D) ^ C)] with T choose ht
  obtain ⟨R, hR, hbudget, run⟩ := choose
  obtain ⟨u, hu, hw, low⟩ := unit_bound hD ht
  have hh : R * D ^ 2 ≤ T := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pad_bounds hpos).1 _)).trans hbudget
  refine ⟨R, u, hR, hh, hu, low, ?_⟩
  intro K _ _ _ hcard x y h W P
  exact LocalExpansion.of_round_up P hD (run K inferInstance inferInstance inferInstance hcard
    u hu hw x y h (2 * W) (P.round_up hpos))

end Unification.OmegaNetworks.Rounds
end

/-! # Returning to the arity scale before bundle padding -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds

open Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h D T R r g u C d ℓ A : ℕ} {W : ℝ}
  (P : Input F x y h D T R g W)
  (hr₀ : 0 < r) (hD : 400 * (g + 1) ≤ D) (hr : r * D ^ 2 ≤ 2 * T)

theorem Concentrated.of_packetize {Q : LocalTerm F x y h u}
    (hc : Concentrated (P.packetize r hr₀ hD hr) Q C d (ℓ + 1)) :
    Concentrated P Q (202 * C) d ℓ := by
  have hD₂ : 2 ≤ D := by omega
  have hD₀ : 0 < D := by omega
  have hd : (2 : ℝ) ≤ D := by exact_mod_cast hD₂
  have Wnonneg : 0 ≤ W := (by positivity : 0 ≤ ((univ.image P.place).card : ℝ) * D * T).trans P.occupied
  have hCW : 0 ≤ (C : ℝ) * W := by positivity
  have hPow : D ^ C ≤ D ^ (202 * C) := Nat.pow_le_pow_right hD₀ (by omega)
  refine ⟨hc.cells.trans (Nat.mul_le_mul_right _ hPow), fun v => (hc.coreDegree v).trans (by omega),
    fun v => (hc.fullDegree v).trans hPow, ?_, ?_, ?_, ?_, ?_⟩
  · have h₁ := hc.frozenCount
    have h₂ : 0 ≤ (Fintype.card Q.freeze.Fixed : ℝ) * D * T := by positivity
    push_cast at h₁ ⊢
    nlinarith only [h₁, h₂, hCW]
  · intro v
    have h₁ := hc.frozenMax v
    have h₂ : 0 ≤ (C : ℝ) * D * T := by positivity
    push_cast at h₁ ⊢
    nlinarith only [h₁, h₂]
  · exact hc.frozenSquare.trans_eq (by push_cast; ring)
  · intro v
    have h₁ := hc.coreMax v
    have h₂ : 0 ≤ Q.charge v.val := (Nat.cast_nonneg _).trans (Q.cover v.val)
    have h₃ := mul_le_mul_of_nonneg_left hd (show 0 ≤ Q.charge v.val * (D : ℝ) ^ ℓ by positivity)
    rw [pow_succ] at h₁
    push_cast at h₁
    linarith only [h₁, h₃]
  · refine hc.coreSum.trans ?_
    push_cast
    have h : (C : ℝ) * (101 * W) ≤ 202 * C * W := by nlinarith only [hCW]
    exact mul_le_mul_of_nonneg_right h (by positivity)

theorem LocalExpansion.of_packetize
    (hc : LocalExpansion (P.packetize r hr₀ hD hr) u C d (ℓ + 1) A) :
    LocalExpansion P u (202 * C) d ℓ (2 * A) := by
  obtain ⟨I, _, Q, c, hN, hEval, hGeo⟩ := hc
  refine ⟨I, inferInstance, Q, c, ?_, ?_, fun i => Concentrated.of_packetize P hr₀ hD hr (hGeo i)⟩
  · have hL : Nat.clog 2 (2 * T + 1) ≤ Nat.clog 2 (T + 1) + 1 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      have h := Nat.le_pow_clog (by decide : 1 < 2) (T + 1)
      omega
    have hA : A * (1 + Nat.clog 2 (2 * T + 1)) ≤ (2 * A) * (1 + Nat.clog 2 (T + 1)) := calc
      _ ≤ A * (2 * (1 + Nat.clog 2 (T + 1))) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
    exact hN.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hA))
  · intro a b
    exact (hEval a b).trans (congrFun (congrFun (P.packetize_eval r hr₀ hD hr) a) b)

end Unification.OmegaNetworks.Rounds
end

/-! # The total frozen arity in a concentration summand -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds
open Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u C d ℓ : ℕ} {W : ℝ}
  {P : Input F x y h D T R g W} {Q : LocalTerm F x y h u}

theorem Concentrated.frozen_total (hc : Concentrated P Q C d ℓ)
    (hD : 0 < D) (hT : 0 < T) :
    (∑ v : Q.freeze.Fixed, Q.charge v.val) ≤ (C : ℝ) * W / Real.sqrt D := by
  let r : ℝ := (C : ℝ) * W
  let a : Q.freeze.Fixed → ℝ := fun v => Q.charge v.val
  let n : ℝ := Fintype.card Q.freeze.Fixed
  let S := ∑ v, (a v) ^ 2
  have hW := (show (0 : ℝ) ≤ (univ.image P.place).card * D * T by positivity).trans P.occupied
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hc₁ : n ≤ r / ((D : ℝ) * T) := by
    apply (le_div_iff₀ (mul_pos hd ht)).mpr
    rw [← mul_assoc]
    exact hc.frozenCount
  have hc₂ : S ≤ r * T := hc.frozenSquare
  have hs : 0 ≤ S := by unfold S; positivity
  have hs' : 0 ≤ ∑ v, a v :=
    sum_nonneg fun v _ => (Nat.cast_nonneg _).trans (Q.cover v.val)
  apply (sq_le_sq₀ hs' (div_nonneg hr (Real.sqrt_nonneg _))).mp
  change (∑ v, a v) ^ 2 ≤ (r / Real.sqrt D) ^ 2
  calc
    _ ≤ n * S := by
      simpa only [card_univ] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := a))
    _ ≤ (r / ((D : ℝ) * T)) * (r * T) :=
      mul_le_mul hc₁ hc₂ hs (by positivity)
    _ = r ^ 2 / (D : ℝ) := by
      field_simp [ne_of_gt hd, ne_of_gt ht]
    _ = _ := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

end Unification.OmegaNetworks.Rounds
end

/-!
# Common record format for a family of round states

Different states may have different diagrams. A stage acts on their
encodings, allowing the controller to inspect the short records and
carry the exposed bits independently.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds
open Assembly Coloring

structure Layer (F : Type) [Field F] (x y : Wire) where
  template : Template F
  volume : ℕ
  height : ℕ
  State : Type 1
  board : State → Board F x y template.scheme.h
  data : State → template.format.obj
  presents : ∀ i, template.Presents (data i) (board i)
  fits : ∀ i, template.scheme.Fits (data i).1 volume height

namespace Layer
variable {F : Type} [Field F] {x y : Wire} (P : Layer F x y)

abbrev graph (i : P.State) := (P.board i).diagram

abbrev encoding : Encoding P.graph where
  scheme := P.template.scheme
  volume := P.volume
  height := P.height
  extra := .vec P.template.scheme.m P.template.header
  data i := (P.data i).2
  rows i := (P.data i).1
  presents i := (P.presents i).pres
  fits := P.fits

abbrev snapshot := P.encoding.snapshot

theorem width : P.snapshot.port.width ≤ P.template.format.width + (P.height + 1) * (2 * P.volume) := by
  change (P.template.format.pair (Fmt.payload _ P.volume P.height)).width ≤ _
  rw [Format.width_pair]
  exact Nat.add_le_add_left (Fmt.width_payload _ _ _) _

/-- Scalar-only stations have had their entries pulled into the branch
weight. This permits discarding them when packing live atoms. -/
def Neutral : Prop :=
  ∀ i v, (P.graph i).arity v = 0 → ∀ z, Transcript.sample ((P.graph i).table v) z = 1

def Loopless : Prop :=
  ∀ i (e : (P.graph i).E), (P.graph i).source e ≠ (P.graph i).target e

def Ready (D T : ℕ) (L θ : ℝ) : Prop :=
  P.template.scheme.k = 0 ∧ P.Neutral ∧ ∀ i, (P.board i).Ready 5 D T L θ

theorem installation {k : Val x → Val y → F} {d u n m : ℕ} {L : Finset (Table F)}
    (R Q : Layer F (copies x d) (copies y d)) (i : R.State)
    (z : F) (h : (fun x y => z * (R.graph i).eval x y) = power k d) (hu : 3 ≤ u)
    (run : Transforms F u L R.snapshot Q.snapshot n)
    (stop : Finishes F u L Q.snapshot m) :
    ∃ I : Installation k d, I.labels = L ∧ I.u = u ∧
      I.cost ≤ 140 * (R.snapshot.port.width + d * (wd x + wd y)) + n + m + 1 := by
  let v := 4 * (wd (copies x d) + wd (copies y d) + 34 * R.encoding.port.width)
  let A : Installation k d :=
    ⟨u, hu, L, R.snapshot, Q.snapshot, i, z, h, v, n, m, R.encoding.start hu i, run, stop⟩
  refine ⟨A, rfl, rfl, ?_⟩
  change v + (n + m) + 4 * (d * wd y) + 1 ≤ 140 * (R.encoding.port.width + d * (wd x + wd y)) + n + m + 1
  simp only [v, wd_copies, mul_add]
  omega

end Layer
end Unification.OmegaNetworks.Rounds
end

/-!
# An encoded contraction with a frozen border

Physical load and the exponent on the full degree are fixed before
choosing the degree of the input graph. Circuit exponents may depend
on this degree. The dependence of the new label width on the old
width is linear, so successive rounds can reuse the labels.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction
open Assembly Packing

variable {F : Type} [Field F] {T : Template F} {x y : Wire}

structure Bound where
  load : ℝ
  width : ℝ
  mass : ℝ

structure Prices (F : Type) [Field F] where
  w : ℕ
  power : ℕ
  W : ℕ
  tag : ∀ j v, 1 ≤ j → j ≤ w → w ^ power ≤ v → ∃ s ≤ W * (2 ^ j * v), Radix.Tag F j v s

structure BorderLimit (F : Type) (x y : Wire) where
  denom : ℕ
  discount : ℕ
  cap : ℕ
  total : ℝ
  test : (C : Type) → [Fintype C] → (a b : Wire) → Fringe a b C → Border F C x y a b → Prop

variable {u v z : ℕ} (A : Attachment T) (L : BorderLimit F x y)

structure Ready (z Δ C : ℕ) (P : Bound) (s : Attachment.Data A x y u) : Prop where
  neutral : s.Neutral
  live : Nonempty s.G.V
  simple : Δ ≤ 3 → ∀ e, s.G.src e ≠ s.G.dst e
  span : ∀ j, u ≤ s.q.core.post.toPresentation.borderWidth j
  parallel : ∀ i, z ≤ s.G.parallelBits i
  scale : s.L.scale = 1 / (L.denom : ℝ)
  discount : s.L.discount = L.discount
  cap : s.L.cap = L.cap
  total : s.L.Z ≤ L.total
  charge : ∀ i, ∃ n : ℕ, z ≤ n ∧ s.L.charge i = n
  test : L.test s.T s.a s.b s.L s.Z
  bounded : s.G.Bounded Δ C P.load
  width : (s.G.X : ℝ) ≤ P.width
  mass : (s.G.mass : ℝ) ≤ P.mass

abbrev frame (u z payload Δ C : ℕ) (P : Bound) :=
  A.frame x y u payload (Ready A L z Δ C P)

def base (r z payload : ℕ) :=
  100 + 2 ^ r + T.scheme.h + Nat.clog 2 (1 + z) + 2 ^ A.k + 2 ^ A.e + 2 ^ T.scheme.e + payload +
    Nat.clog 2 (1 + T.scheme.ℓ + A.ℓ)

def short (r z payload : ℕ) := base A r z payload + T.scheme.ℓ + A.ℓ + T.count

def size (p : Prices F) (r z payload H : ℕ) :=
  let R := short A r z payload
  2 ^ T.scheme.m * (100 + p.w + p.w ^ p.power + p.W + R) ^ H +
    2 ^ (T.scheme.m + T.scheme.h) * (R + p.W) ^ H + (wd x + wd y) * (100 + payload + p.W) ^ H

def after (P : Bound) (K : ℕ) (ρ c σ : ℝ) : Bound :=
  ⟨K * P.load, ρ * P.width + c * (L.total + σ), P.mass + 2 * P.width⟩

structure Input (P : Bound) (p : Prices F) (r b u v z payload d B K H : ℕ)
    (σ : ℝ) : Prop where
  units : u = b * v
  zpos : 0 < z
  vpos : z ≤ v
  load : (u : ℝ) ≤ P.load
  ceiling : P.load ≤ B * z
  denom : 0 < L.denom
  scale : L.denom ≤ B
  discount : 2 ^ L.discount ≤ B
  total : 0 ≤ L.total
  group : r ≤ T.scheme.h
  room : K ≤ 2 ^ r
  degree : T.scheme.d ≤ d
  full : T.full = true
  single : T.scheme.k = 0
  positive : 0 < H
  alphabet : Nat.clog 2 (Nat.card F) ≤ 2 ^ r
  four : 4 * T.scheme.h ≤ T.scheme.m
  small : (short A r z payload) ^ H ≤ T.scheme.m
  upper : 2 * T.scheme.m ≤ p.w
  width : 0 ≤ P.width
  mass : 0 ≤ P.mass
  history : P.mass + 2 * P.width ≤ L.cap
  slack : (K : ℝ) * P.load * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) ≤ σ * (2 : ℝ) ^ r

structure Output (P : Bound) (p : Prices F) (r u v z payload Δ Δ' C C' K H : ℕ)
    (ρ c σ : ℝ) where
  next : Template F
  pack : Attachment next
  height : next.scheme.h + r = T.scheme.h
  lower : T.scheme.m ≤ next.scheme.m
  upper : next.scheme.m ≤ T.scheme.m + r + K
  degree : next.scheme.d ≤ H
  full : next.full = true
  single : next.scheme.k = 0
  spans : 2 ^ next.scheme.e ≤ H
  stations : pack.k ≤ A.k + r + K
  outer : 2 ^ pack.e ≤ 2 ^ A.e + H
  counters : next.count ≤ (base A r z payload) ^ H
  labels : next.scheme.ℓ + pack.ℓ ≤ H * (T.scheme.ℓ + A.ℓ) + (base A r z payload) ^ H
  keys : Finset (Table F)
  few : keys.card ≤ (short A r z payload) ^ H
  transfer : Transforms F ((short A r z payload) ^ H) keys
    (frame A L u z payload Δ C P) (frame pack L v z payload Δ' C' (after L P K ρ c σ))
    (size (x := x) (y := y) A p r z payload H)

def Phase (k : Type) [Field k] (Δ Δ' b e K : ℕ) (ρ c : ℝ) : Prop :=
  ∀ C d B, Δ ≤ C → ∃ H, 0 < H ∧ ∀ (F : Type) [Field F] [Fintype F] [Algebra k F]
    {x y : Wire} {T : Template F} (A : Attachment T) (L : BorderLimit F x y)
    (P : Bound) (p : Prices F) (r u v z payload : ℕ) (σ : ℝ),
    Input A L P p r b u v z payload d B K H σ →
    Nonempty (Output A L P p r u v z payload Δ Δ' C (C ^ e) K H ρ c σ)

end Unification.OmegaNetworks.Rounds.Contraction
end

/-! # Shorter payloads may use a padded tag above the price threshold -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction.Prices
open Coloring Assembly

variable {F : Type} [Field F] (p : Prices F)

def fee (j v : ℕ) := 1000 * (1 + p.W) * 2 ^ j * (v + 1 + p.w ^ p.power)

theorem access {u j : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (hj : 1 ≤ j) (hw : j ≤ p.w) (v : ℕ) :
    Access F u L j v (p.fee j v) := by
  let x := v + p.w ^ p.power
  obtain ⟨s, hs, tag⟩ := p.tag j x hj hw (Nat.le_add_left ..)
  intro A ha
  have h := Access.tag (L := L) hu tag A (ha.trans (Nat.le_add_right ..))
  refine h.mono (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hs) _) ?_)
  have h' (x W j a v : ℕ) :
      4 * (W * (a * (v + x))) + 1000 * a * (j + (v + x) + 1) ≤
        4 * (1000 * (1 + W) * a * (v + 1 + x)) + 1000 * a * (j + v + 1) := by ring_nf; omega
  exact h' _ _ _ _ _

end Unification.OmegaNetworks.Rounds.Contraction.Prices
end

/-! # The common grouping for a layer of boards -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Layer
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)

def trial (hp : P.Ready H T L θ) (hn : P.Loopless)
    (hs : ∀ i, ((P.board i).seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (P.template.scheme.h - a))
    (he : ((wd x + wd y : ℕ) : ℝ) * H ≤ L) (i : P.State) : b.Trial (P.presents i) L where
  ready := hp.2.2 i
  slack := hs i
  ext := he
  neutral := hp.2.1 i
  loopless := hn i
  plan := ((P.presents i).plan b.ha (by decide) b.pos b.hT (hp.2.2 i)).some

end Unification.OmegaNetworks.Rounds.Layer
end

/-! # A snapshot of the local inputs after grouping a layer -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Layer
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)
    (t : ∀ i, b.Trial (P.presents i) L)

abbrev groupedVolume := 2 ^ b.target.m + wd x + wd y

def grouped (q : ℕ) : Snapshot.{1} F x y where
  state := P.State
  eval i := ((t i).normal q).diagram.eval
  port := b.target.format.pair (Fmt.payload b.target.m (P.groupedVolume b) P.height)
  encode i a c := (b.data (P.data i), b.target.store _ ((t i).fits (P.fits i)) ((t i).order.exterior a c))

end Unification.OmegaNetworks.Rounds.Layer
end

/-! # A grouped input with the original one-step host graph marked -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Layer
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)
    (t : ∀ i, b.Trial (P.presents i) L)

def masked (q : ℕ) : Snapshot.{1} F x y where
  state := P.State
  eval i := ((t i).normal q).diagram.eval
  port := b.target.format.pair (b.Flags.pair (Fmt.payload b.target.m (P.groupedVolume b) P.height))
  encode i a c := (b.data (P.data i), b.status (P.data i), ((P.grouped b t q).encode i a c).2)

end Unification.OmegaNetworks.Rounds.Layer
end

/-! # The dyadic banks and their child channels fit the sorting range -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction.Beat
open Assembly
variable {F : Type} [Field F] {x y : Wire} {T : Template F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r b u v z payload d B K H : ℕ} {σ : ℝ}

private theorem bank_size (m n h w : ℕ) (hm : 2 * n + h + 4 ≤ m) (hw : 2 * m ≤ w) :
    2 ^ (n + 1) * ((h + 1) * (2 ^ m + 2 ^ (m + (n + 1)))) < 2 ^ w := by
  have hx : 2 ^ m + 2 ^ (m + (n + 1)) ≤ 2 ^ (m + (n + 1) + 1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)) _
  calc
    _ ≤ 2 ^ (n + 1) * (2 ^ h * 2 ^ (m + (n + 1) + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self hx)
    _ = 2 ^ ((n + 1) + (h + (m + (n + 1) + 1))) := by rw [← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem fanout (h : Input A L P p r b u v z payload d B K H σ) :
    2 ^ (r + 1) * ((payload + 1) * (2 ^ T.scheme.m + 2 ^ (T.scheme.m + (r + 1)))) < 2 ^ p.w := by
  apply bank_size _ _ _ _ _ h.upper
  have hs : short A r z payload ≤ T.scheme.m :=
    (Nat.le_self_pow h.positive.ne' _).trans h.small
  have hj := h.group
  have ha := Nat.two_pow_pos A.k
  have hb := Nat.two_pow_pos A.e
  have hc := Nat.two_pow_pos T.scheme.e
  have hr : r < 2 ^ r := Nat.lt_two_pow_self
  unfold short base at hs
  omega

end Unification.OmegaNetworks.Rounds.Contraction.Beat
end

/-! # Common bounds on the widths and counters in both phases -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r b u v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r b u v z payload d B K H σ)
  (q : (frame A L u z payload Δ C P).state)

include h in
theorem size_bound (j : q.val.q.core.post.toPresentation.BorderSpan) :
    q.val.q.core.post.toPresentation.borderWidth j ≤ B * z := by
  let s := q.val.q.core.post
  let t := q.val.G.units.place j.val.1
  have hu : (s.atBlock t).peer 0 j.val.2 = none := by
    have he := j.property.2
    rw [s.vertex_eq] at he
    exact Option.map_eq_none_iff.mp he
  have hh : s.toPresentation.borderWidth j = (s.atBlock t).width 0 j.val.2 := by
    rw [Scheme.Presentation.borderWidth, s.vertex_eq]
    rfl
  have hs : s.toPresentation.borderWidth j ≤ q.val.G.tetherLoad t := by
    rw [hh, ← s.exterior_volume]
    unfold Pattern.volume
    apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.val.2))
    simp [hu]
  refine hs.trans ?_
  have hl := (q.val.G.core_le_load t.1 t.2).trans ((q.property.1.bounded.2.2 t.1 t.2).trans h.ceiling)
  have he : (q.val.G.tetherLoad t : ℝ) ≤ B * (z : ℝ) := (le_add_of_nonneg_right (by positivity)).trans hl
  exact_mod_cast he

def precision (z B g : ℕ) := Nat.clog 2 (B * g * B * z + 1)

variable (g : ℕ)

include h in
theorem count_bound {m : ℕ} (hb' : m ≤ B) :
    (m : ℝ) * (g * P.load) < 2 ^ (precision z B g) := by
  have hn : (B * g * B) * z < 2 ^ (precision z B g) := Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)
  have hm : (m : ℝ) ≤ B := Nat.cast_le.mpr hb'
  calc
    _ ≤ (B : ℝ) * ((g : ℝ) * (B * z)) :=
      mul_le_mul hm (mul_le_mul_of_nonneg_left h.ceiling (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.load)) (Nat.cast_nonneg _)
    _ = ((B * g * B) * z : ℕ) := by simp only [Nat.cast_mul, mul_assoc]
    _ < _ := by exact_mod_cast hn

variable {a z' : ℕ} (G : HostNet F q.val.L a z')

include h in
theorem valid_of_charge (hmass : G.mass ≤ q.val.L.cap) (bound : ∀ v i, G.load v i ≤ g * P.load) :
    (Template.Meter.bounded (precision z B g) (1 / (L.denom : ℝ)) (1 / (2 : ℝ) ^ L.discount)).Valid G := by
  have he := q.property.1
  have hscale : g * P.load < q.val.L.scale * (2 : ℝ) ^ (precision z B g) := by
    rw [he.scale, one_div_mul_eq_div, lt_div_iff₀ (Nat.cast_pos.mpr h.denom)]
    exact (mul_comm _ _).trans_lt (count_bound h g h.scale)
  have hrate : (2 : ℝ) ^ q.val.L.discount * (g * P.load) < 2 ^ (precision z B g) := by
    simpa only [he.discount, Nat.cast_pow, Nat.cast_ofNat] using count_bound h g h.discount
  have hm := Template.Meter.valid_of_charge (G) (precision z B g) _ hmass bound hscale hrate (by
      intro j
      obtain ⟨u, _, hu⟩ := he.charge j
      exact ⟨u, hu⟩)
  change (Template.Meter.bounded _ q.val.L.scale (1 / (2 : ℝ) ^ q.val.L.discount)).Valid G at hm
  rw [he.scale, he.discount] at hm
  exact hm

include h in
theorem charges (bound : ∀ v i, G.load v i ≤ g * P.load) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t, δ ≤ q.val.L.scale * q.val.L.charge t) ∧
      ∀ v i, G.load v i ≤ (B * g * B : ℕ) * δ := by
  have hd : (0 : ℝ) < L.denom := Nat.cast_pos.mpr h.denom
  refine ⟨(z : ℝ) / L.denom, div_pos (Nat.cast_pos.mpr h.zpos) hd, ?_, ?_⟩
  · intro t
    obtain ⟨n, hn, hq⟩ := q.property.1.charge t
    rw [hq, q.property.1.scale, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) hd.le
  · intro v i
    refine ((bound v i).trans (mul_le_mul_of_nonneg_left h.ceiling (Nat.cast_nonneg _))).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ hd, Nat.cast_mul, Nat.cast_mul]
    have hpos : 0 ≤ (g : ℝ) * (B * z) := by positivity
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.scale) hpos).trans_eq (by ring)

end Unification.OmegaNetworks.Rounds.Contraction
end

/-! # Parameters for uniform bounds during contractions with a fixed border -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction
open Assembly Packing
export BatchDescent.Phase (Poly)
namespace Poly
export OmegaNetworks.BatchDescent.Phase.Poly (const of_le pow_sum)
end Poly

structure Case (k : Type) [Field k] (b d B : ℕ) where
  F : Type
  [field : Field F]
  [finite : Fintype F]
  [alg : Algebra k F]
  x : Wire
  y : Wire
  T : Template F
  A : Attachment T
  L : BorderLimit F x y
  P : Bound
  p : Prices F
  r : ℕ
  u : ℕ
  v : ℕ
  z : ℕ
  payload : ℕ
  K : ℕ
  H : ℕ
  σ : ℝ
  h : Input A L P p r b u v z payload d B K H σ

attribute [instance] Case.field Case.finite Case.alg

namespace Case
variable {k : Type} [Field k] {b d B : ℕ} (i : Case k b d B)
local notation "I" => Case k b d B

abbrev m := i.T.scheme.m
abbrev height := i.T.scheme.h
abbrev a := i.height - i.r
abbrev n := i.height - i.a
abbrev base := Contraction.base i.A i.r i.z i.payload
abbrev short := Contraction.short i.A i.r i.z i.payload
abbrev block := i.short + i.p.W
abbrev outer := 100 + i.payload + i.p.W
abbrev long := 100 + i.p.w + i.p.w ^ i.p.power + i.p.W + i.short

theorem n_eq : i.n = i.r := Nat.sub_sub_self i.h.group
theorem positive : 0 < i.v := i.h.zpos.trans_le i.h.vpos

private theorem nonneg : 0 ≤ 2 ^ i.r ∧ 0 ≤ 2 ^ i.A.k ∧ 0 ≤ 2 ^ i.A.e ∧ 0 ≤ 2 ^ i.T.scheme.e :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem base_two : 2 ≤ i.base := by unfold base Contraction.base; have := i.nonneg; omega
theorem base_short : i.base ≤ i.short := by unfold short Contraction.short base; omega
theorem short_block : i.short ≤ i.block := Nat.le_add_right ..
theorem outer_block : i.outer ≤ i.block := by
  unfold outer block short Contraction.short Contraction.base
  have := i.nonneg
  omega
theorem block_long : i.block ≤ i.long := by unfold block long; have := Nat.zero_le (i.p.w ^ i.p.power); omega
theorem short_two : 2 ≤ i.short := i.base_two.trans i.base_short
theorem block_two : 2 ≤ i.block := i.short_two.trans i.short_block
theorem outer_two : 2 ≤ i.outer := by unfold outer; omega
theorem long_two : 2 ≤ i.long := i.block_two.trans i.block_long

abbrev Base (f : I → ℕ) := Poly base f
abbrev Short (f : I → ℕ) := Poly short f
abbrev Block (f : I → ℕ) := Poly block f
abbrev Outer (f : I → ℕ) := Poly outer f
abbrev Long (f : I → ℕ) := Poly long f

variable {f : Case k b d B → ℕ}

theorem Base.short (h : Base f) : Short f := h.grow base_short
theorem Short.block (h : Short f) : Block f := h.grow short_block
theorem Outer.block (h : Outer f) : Block f := h.grow outer_block
theorem Block.long (h : Block f) : Long f := h.grow block_long
theorem Short.long (h : Short f) : Long f := h.block.long

theorem base_const (c : ℕ) : Base (fun _ : I => c) := Poly.const base_two c
theorem short_const (c : ℕ) : Short (fun _ : I => c) := Poly.const short_two c
theorem block_const (c : ℕ) : Block (fun _ : I => c) := Poly.const block_two c
theorem outer_const (c : ℕ) : Outer (fun _ : I => c) := Poly.const outer_two c
theorem long_const (c : ℕ) : Long (fun _ : I => c) := Poly.const long_two c

theorem blocks : Base (fun i : I => 2 ^ i.r) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem levels : Base (fun i : I => i.height) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base height; have := i.nonneg; omega)
theorem units : Base (fun i : I => Nat.clog 2 (1 + i.z)) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem stations : Base (fun i : I => 2 ^ i.A.k) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem ports : Base (fun i : I => 2 ^ i.A.e) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem spans : Base (fun i : I => 2 ^ i.T.scheme.e) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem lengths : Base (fun i : I => Nat.clog 2 (1 + i.T.scheme.ℓ + i.A.ℓ)) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem counters : Short (fun i : I => i.T.count) :=
  Poly.of_le short_two (fun i => by unfold short Contraction.short; omega)
theorem bits : Short (fun i : I => i.T.scheme.ℓ) :=
  Poly.of_le short_two (fun i => by unfold short Contraction.short; omega)
theorem labels : Short (fun i : I => i.A.ℓ) :=
  Poly.of_le short_two (fun i => by unfold short Contraction.short; omega)
theorem price : Outer (fun i : I => i.p.W) := Poly.of_le outer_two (fun _ => Nat.le_add_left ..)
theorem loads : Outer (fun i : I => i.payload) := Poly.of_le outer_two (fun i => by unfold outer; omega)
theorem world : Long (fun i : I => i.p.w) :=
  Poly.of_le long_two (fun i => by unfold long; have := Nat.zero_le (i.p.w ^ i.p.power); omega)
theorem power : Long (fun i : I => i.p.w ^ i.p.power) := Poly.of_le long_two (fun i => by unfold long; omega)
theorem hosts : Long (fun i : I => i.m) := world.mono fun i => (Nat.le_mul_of_pos_left _ (by decide)).trans i.h.upper
theorem groups : Base (fun i : I => i.a) := levels.mono fun _ => Nat.sub_le ..
theorem tiles : Base (fun i : I => 2 ^ i.n) := by simpa only [n_eq] using (blocks : Base (fun i : I => _))
theorem slots : Base (fun i : I => 2 ^ i.T.scheme.d) :=
  (base_const (2 ^ d)).mono fun i => Nat.pow_le_pow_right (by decide) i.h.degree

end Case
end Unification.OmegaNetworks.Rounds.Contraction
end

/-!
# Charges on host addresses and short block records

Multiplication by a short quantity is allowed in both terms of the
budget. Multiplication by the world size is confined to the first.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction.Case
variable {κ : Type} [Field κ] {b d B : ℕ}
local notation "I" => Case κ b d B

def Mixed (j f : I → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ 2 ^ (j i) * i.long ^ k + 2 ^ (j i + i.height) * i.block ^ k

abbrev Cost (f : I → ℕ) := Mixed m f
abbrev Row (f : I → ℕ) := Mixed (fun _ => 0) f

variable {j f g n : Case κ b d B → ℕ}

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
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.block_two ..))

theorem mul (h : Mixed j f) (h' : Block g) : Mixed j (fun i => f i * g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'.bound
  refine ⟨l + k, fun i => (Nat.mul_le_mul (hl i) (hk i)).trans ?_⟩
  simp only [add_mul, mul_assoc, pow_add]
  gcongr
  exact i.block_long

theorem left (h : Mixed j f) (h' : Block g) : Mixed j (fun i => g i * f i) :=
  (h.mul h').mono fun _ => le_of_eq (mul_comm ..)

theorem scale (h : Mixed j f) (k : ℕ) : Mixed j (fun i => k * f i) := h.left (block_const k)

theorem long (j : I → ℕ) (h : Long f) : Mixed j (fun i => 2 ^ (j i) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_right ..)⟩

theorem short (j : I → ℕ) (h : Block f) : Mixed j (fun i => 2 ^ (j i + i.height) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_left ..)⟩

end Mixed

theorem Long.row (h : Long f) : Row f := by
  simpa only [pow_zero, one_mul] using Mixed.long (fun _ => 0) h

theorem Block.blocks (h : Block f) : Row (fun i => 2 ^ i.height * f i) := by
  simpa only [zero_add] using Mixed.short (fun _ => 0) h

theorem Block.groups (h : Block f) : Row (fun i => 2 ^ i.a * f i) :=
  h.blocks.mono (fun i => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))

theorem Row.hosts (h : Row f) : Cost (fun i => 2 ^ i.m * f i) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun i => ?_⟩
  simpa only [pow_zero, one_mul, zero_add, mul_add, ← mul_assoc, ← pow_add] using Nat.mul_le_mul_left (2 ^ i.m) (hk i)

theorem Row.expand (h : Row f) (h' : Block (fun i => 2 ^ n i)) :
    Cost (fun i => 2 ^ (i.m + n i) * f i) := by
  simpa only [pow_add, mul_assoc] using Row.hosts (h.left h')

theorem Row.cost (h : Row f) : Cost f :=
  h.hosts.mono fun _ => Nat.le_mul_of_pos_left _ (by positivity)

/-- Payload transfer can pay a separate charge per exterior bit. -/
def Total (f : I → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ size (x := i.x) (y := i.y) i.A i.p i.r i.z i.payload k

theorem Cost.total (h : Cost f) : Total f :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hk i).trans (Nat.le_add_right ..)⟩

theorem Outer.total (h : Outer f) : Total (fun i => (wd i.x + wd i.y) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_left ..)⟩

theorem Total.mono (h : Total f) (hg : ∀ i, g i ≤ f i) : Total g :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hg i).trans (hk i)⟩

theorem Total.add (h : Total f) (h' : Total g) : Total (fun i => f i + g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨max l k + 1, fun i => (Nat.add_le_add (hl i) (hk i)).trans ?_⟩
  have aux (s a : ℕ) (hs : 2 ≤ s) := Nat.mul_le_mul_left a (Poly.pow_sum hs l k)
  have h₁ := aux _ (2 ^ i.m) i.long_two
  have h₂ := aux _ (2 ^ (i.m + i.height)) i.block_two
  have h₃ := aux _ (wd i.x + wd i.y) i.outer_two
  simp only [mul_add] at h₁ h₂ h₃
  change (2 ^ i.m * i.long ^ l + 2 ^ (i.m + i.height) * i.block ^ l + (wd i.x + wd i.y) * i.outer ^ l) +
    (2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.height) * i.block ^ k + (wd i.x + wd i.y) * i.outer ^ k) ≤
    2 ^ i.m * i.long ^ _ + 2 ^ (i.m + i.height) * i.block ^ _ + (wd i.x + wd i.y) * i.outer ^ _
  omega

theorem Total.mul (h : Total f) (h' : Outer g) : Total (fun i => f i * g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'.bound
  refine ⟨l + k, fun i => (Nat.mul_le_mul (hl i) (hk i)).trans ?_⟩
  change (2 ^ i.m * i.long ^ l + 2 ^ (i.m + i.height) * i.block ^ l + (wd i.x + wd i.y) * i.outer ^ l) * i.outer ^ k ≤
    2 ^ i.m * i.long ^ (l + k) + 2 ^ (i.m + i.height) * i.block ^ (l + k) + (wd i.x + wd i.y) * i.outer ^ (l + k)
  rw [add_mul, add_mul]
  simp only [pow_add, mul_assoc]
  gcongr
  · exact i.outer_block.trans i.block_long
  · exact i.outer_block

theorem Total.left (h : Total f) (h' : Outer g) : Total (fun i => g i * f i) :=
  (h.mul h').mono fun _ => le_of_eq (mul_comm ..)

theorem Total.scale (h : Total f) (k : ℕ) : Total (fun i => k * f i) := h.left (outer_const k)

end Unification.OmegaNetworks.Rounds.Contraction.Case
end

/-! # Controlling widths after an expansion of hosts -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction.Case
open Assembly Coloring
variable {κ : Type} [Field κ] {b d B : ℕ}
local notation "I" => Case κ b d B

structure Child (N : (i : I) → Template i.F) (δ : I → ℕ) : Prop where
  extent : ∀ i, (N i).scheme.h ≤ i.height
  allocation : ∀ i, (N i).scheme.m ≤ i.m + δ i
  growth : Short (fun i : I => 2 ^ δ i)
  single : ∀ i, (N i).scheme.k = 0
  spans : Short (fun i : I => 2 ^ (N i).scheme.e)
  neighbors : Short (fun i : I => 2 ^ (N i).scheme.d)
  bits : Short (fun i : I => (N i).scheme.ℓ)
  count : Short (fun i : I => (N i).count)

namespace Child

theorem parent : Child (fun i : I => i.T) (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, short_const 1, fun i : I => i.h.single,
    Case.spans.short, Case.slots.short, Case.bits, counters⟩

variable {N : (i : Case κ b d B) → Template i.F} {δ f : Case κ b d B → ℕ} (H : Child N δ)
include H

theorem layer (h : Block f) : Row (fun i : I => 2 ^ (N i).scheme.h * f i) :=
  h.blocks.mono (fun i : I => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.extent i)))

theorem cost (h : Row f) : Cost (fun i : I => 2 ^ (N i).scheme.m * f i) :=
  (h.expand H.growth.block).mono
    (fun i : I => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.allocation i)))

theorem address : Long (fun i : I => (N i).scheme.m) :=
  (hosts.add H.growth.long.of_exp).mono H.allocation

theorem format : Cost (fun i : I => (N i).format.width) := by
  have top := Long.row (((H.neighbors.long.mul (H.address.add (long_const 2))).add (long_const 2)))
  have body := H.layer (H.bits.block.add H.count.block)
  refine (H.cost (top.add body)).mono fun i : I => ?_
  rw [Template.width]

theorem scheme : Cost (fun i : I => (N i).scheme.format.width) := by
  refine H.format.mono fun i : I => ?_
  rw [Format.width_pair]
  exact Nat.le_add_right ..

variable {j v : Case κ b d B → ℕ} (hj : Short (fun i => 2 ^ j i)) (hv : Row v)

include hj hv

theorem expand : Cost (fun i : I => 2 ^ ((N i).scheme.m + j i) * v i) := by
  simpa only [pow_add, mul_assoc] using H.cost (hv.left hj.block)

theorem access : Cost (fun i : I => i.p.fee ((N i).scheme.m + j i) (v i)) := by
  have p : Block (fun i : I => 1000 * (1 + i.p.W)) := (block_const 1000).mul ((block_const 1).add price.block)
  have w : Row (fun i : I => v i + 1 + i.p.w ^ i.p.power) := (hv.add (long_const 1).row).add Case.power.row
  refine ((H.expand hj w).left p).mono fun i => ?_
  rw [Prices.fee, mul_assoc]

theorem gather : Cost (fun i : I =>
    gatherCost ((N i).scheme.m) (j i) (v i) (i.p.fee ((N i).scheme.m + j i) (v i))) := by
  have m := H.address
  have q := m.add hj.long.of_exp
  have hi := ((long_const 100).add ((q.add ((long_const 3).mul m)).add (long_const 1))).pow 200
  have w := ((Long.row q).add hv).add (long_const 1).row
  refine ((((H.access hj hv).scale 4).add ((H.expand hj (Long.row hi)).scale 4)).add
    ((H.expand hj w).scale 1100)).mono fun i => ?_
  rw [gatherCost, mul_assoc 1100]

theorem read : Cost (fun i : I =>
    Window.readCost ((N i).scheme.m) (j i) (v i) (i.p.fee ((N i).scheme.m + j i) (v i))) :=
  (H.gather hj hv).add ((H.cost (((H.address.row.add hv).left hj.block).add hv)).scale 1000)

end Child
end Unification.OmegaNetworks.Rounds.Contraction.Case
end

/-! # Budgets for common headers and per-block fields -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction.Case
open Coloring Assembly

variable {κ : Type} [Field κ] {b d B : ℕ}
local notation "I" => Case κ b d B

namespace Width
variable {A E : Case κ b d B → Format} {t f g : Case κ b d B → ℕ}

theorem expMax (h : Poly t (fun i => 2 ^ f i)) (k : Poly t (fun i => 2 ^ g i)) :
    Poly t (fun i => 2 ^ max (f i) (g i)) := by
  refine (h.add k).mono fun i => ?_
  rcases le_total (f i) (g i) with h|h
  · rw [max_eq_right h]; exact Nat.le_add_left ..
  · rw [max_eq_left h]; exact Nat.le_add_right ..

theorem bit : Short (fun _ : I => Format.bit.width) := short_const _
theorem addr (h : Poly t f) : Poly t (fun i => (Format.addr (f i)).width) :=
  h.mono (fun _ => (Format.width_addr _).le)
theorem pair (h : Poly t (fun i => (A i).width)) (k : Poly t (fun i => (E i).width)) :
    Poly t (fun i => ((A i).pair (E i)).width) :=
  (h.add k).mono (fun _ => (Format.width_pair ..).le)
theorem vec (h : Poly t (fun i => 2 ^ f i)) (k : Poly t (fun i => (A i).width)) :
    Poly t (fun i => (Format.vec (f i) (A i)).width) :=
  (h.mul k).mono (fun _ => (Format.width_vec ..).le)
theorem pack {n : I → ℕ} (h : Mixed n (fun i => (A i).width)) (k : Mixed n (fun i => (E i).width)) :
    Mixed n (fun i => ((A i).pair (E i)).width) :=
  (h.add k).mono (fun _ => (Format.width_pair ..).le)
theorem many (h : Short (fun i => 2 ^ f i)) (k : Row (fun i => (A i).width)) :
    Row (fun i => (Format.vec (f i) (A i)).width) :=
  (k.left h.block).mono (fun _ => (Format.width_vec ..).le)
end Width

namespace Child
variable {N : (i : Case κ b d B) → Template i.F} {δ : Case κ b d B → ℕ}
  {A : Case κ b d B → Format} (h : Child N δ)
include h

theorem vector (a : Row (fun i => (A i).width)) :
    Cost (fun i => (Format.vec (N i).scheme.m (A i)).width) :=
  (h.cost a).mono (fun _ => (Format.width_vec ..).le)

theorem stack (a : Short (fun i => (A i).width)) :
    Row (fun i => (Format.vec (N i).scheme.h (A i)).width) :=
  (h.layer a.block).mono (fun _ => (Format.width_vec ..).le)

theorem bank (a : Row (fun i => (A i).width)) :
    Cost (fun i => (Fmt.bank (N i).scheme.m (N i).scheme.d (A i)).width) :=
  h.vector (Width.pack (Long.row (Width.vec h.neighbors.long (Width.addr h.address))) a)

theorem attached {Z : (i : I) → Attachment (N i)} (a : Short (fun i => (Z i).ℓ)) :
    Cost (fun i => (Z i).format.width) :=
  Width.pack h.format (h.vector (h.stack (Width.addr a)))

end Child
end Unification.OmegaNetworks.Rounds.Contraction.Case
end

/-!
# Uniform sorting prices over extensions of the ground field

Choose the exponent of the width threshold before the extension
field is chosen. Mapping a permutation tensor to the extension
preserves its cost and all its zero-one entries.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction.Prices
open Filter

variable {F : Type} [Field F]

def extend (p : Prices F) (K : Type) [Field K] [Algebra F K] : Prices K where
  w := p.w
  power := p.power
  W := p.W
  tag j v hj hw hv := by
    obtain ⟨m, hm, ht⟩ := p.tag j v hj hw hv
    exact ⟨m, hm, Assembly.tag_map ht⟩

private theorem pad (h A : ℕ) (hh : 16 ≤ h) :
    16 * h + (16 * h) ^ A ≤ h ^ (2 * (A + 1) + 1) := by
  have ha : 16 * h ≤ h ^ 2 := by rw [pow_two]; gcongr
  have hb : h ^ 2 ≤ h ^ (2 * (A + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hc : (16 * h) ^ A ≤ h ^ (2 * (A + 1)) := calc
    _ ≤ (h ^ 2) ^ A := Nat.pow_le_pow_left ha _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ h ^ (2 * (A + 1)) + h ^ (2 * (A + 1)) := Nat.add_le_add (ha.trans hb) hc
    _ ≤ _ := by rw [pow_succ, ← mul_two]; gcongr; omega

theorem eventual (wide : Radix.WideTag F) {τ : ℝ} (hτ : 0 < τ) :
    ∃ R : ℕ, ∀ᶠ n : ℕ in atTop,
      let h := Nat.clog 2 n
      ∀ (K : Type) [Field K] [Algebra F K], ∃ p : Prices K,
        p.w = 16 * h ∧ p.w + p.w ^ p.power ≤ h ^ R ∧ (p.W : ℝ) ≤ (h : ℝ) ^ τ := by
  obtain ⟨A, C, hC, h⟩ := Assembly.wide_cost wide (half_pos hτ)
  refine ⟨2 * (A + 1) + 1, ?_⟩
  have grows := (tendsto_rpow_atTop (half_pos hτ)).comp Shaving.tendsto_height
  filter_upwards [Shaving.tendsto_height.eventually_ge_atTop 16,
    grows.eventually_ge_atTop (C * (16 : ℝ) ^ (τ / 2) + 1)] with n hn hg
  intro t K _ _
  let p : Prices F := ⟨16 * t, A, ⌈C * ((16 * t : ℕ) : ℝ) ^ (τ / 2)⌉₊, h (16 * t)⟩
  have ht : 16 ≤ t := by exact_mod_cast hn
  refine ⟨p.extend K, rfl, pad t A ht, ?_⟩
  have hn' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  calc
    _ ≤ C * ((16 * t : ℕ) : ℝ) ^ (τ / 2) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ (C * (16 : ℝ) ^ (τ / 2) + 1) * (t : ℝ) ^ (τ / 2) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity),
        add_mul, one_mul, mul_assoc]
      exact add_le_add_right (Real.one_le_rpow hn' (half_pos hτ).le) _
    _ ≤ (t : ℝ) ^ (τ / 2) * (t : ℝ) ^ (τ / 2) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity), add_halves]

end Unification.OmegaNetworks.Rounds.Contraction.Prices
end

/-! # The two elementary operations on an attached core -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction
open Packing

def SubroundRule (k : Type) [Field k] : Prop :=
  ∀ (P : Gadget k) Δ, 3 ≤ Δ → ∃ K, 0 < K ∧ Phase k Δ (Δ ^ degreePower) P.b degreePower K P.ratio 1

def ResetRule (k : Type) [Field k] : Prop :=
  ∀ (y w Δ : ℕ) (R : Rotor k (2 ^ y) w) (c : ℝ), 0 < w → 3 ≤ Δ → 4 * coreBins Δ ≤ 2 ^ y →
    1 ≤ c → (Fintype.card R.E : ℝ) ≤ c * (2 : ℝ) ^ y * w →
    ∃ K, 0 < K ∧ Phase k Δ 3 1 (900 + 2 ^ y + 1) K (2 * resetWidth c w) (2 * resetWidth c w)

end Unification.OmegaNetworks.Rounds.Contraction
end

/-! # Interface to a fixed number of reductions on an attached core -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction

open Assembly
variable {F : Type} [Field F] {x y : Wire} {T Y : Template F}

structure Growth (A : Attachment T) (A' : Attachment Y) (r z payload n K H : ℕ) : Prop where
  height : Y.scheme.h + n * r = T.scheme.h
  lower : T.scheme.m ≤ Y.scheme.m
  upper : Y.scheme.m ≤ T.scheme.m + n * r + K
  degree : Y.scheme.d ≤ H
  full : Y.full = true
  single : Y.scheme.k = 0
  spans : 2 ^ Y.scheme.e ≤ H
  stations : A'.k ≤ A.k + n * r + K
  outer : 2 ^ A'.e ≤ 2 ^ A.e + H
  counters : Y.count ≤ (base A r z payload) ^ H
  labels : Y.scheme.ℓ + A'.ℓ ≤ H * (T.scheme.ℓ + A.ℓ) + (base A r z payload) ^ H

variable (A : Attachment T) (L : BorderLimit F x y)

def limit (P : Bound) (K : ℕ) (ρ c σ : ℝ) : Bound :=
  {after L P K ρ c σ with mass := P.mass + 2 * K * (P.width + (L.total + σ))}

structure Start (P : Bound) (p : Prices F) (r b u v z payload d B n K H : ℕ) (σ : ℝ) : Prop
    extends Input A L P p r b u v z payload d B K H σ where
  nonneg : 0 ≤ σ
  height : n * r ≤ T.scheme.h
  space : 2 * (T.scheme.m + n * r + K) ≤ p.w
  reserve : P.mass + 2 * K * (P.width + (L.total + σ)) ≤ L.cap

structure Stop (P : Bound) (p : Prices F) (r u v z payload Δ Δ' C C' n K H : ℕ)
    (ρ c σ : ℝ) where
  next : Template F
  pack : Attachment next
  growth : Growth A pack r z payload n K H
  keys : Finset (Table F)
  few : keys.card ≤ (short A r z payload) ^ H
  transfer : Transforms F ((short A r z payload) ^ H) keys
    (frame A L u z payload Δ C P) (frame pack L v z payload Δ' C' (limit L P K ρ c σ))
    (size (x := x) (y := y) A p r z payload H)

structure Block (k : Type) [Field k] (Δ Δ' b n e K : ℕ) (ρ c : ℝ) : Prop where
  unit : 0 < b
  steps : 0 < n
  overhead : 0 < K
  degree : ∀ C, Δ ≤ C → Δ' ≤ C ^ e
  factor : 0 ≤ ρ
  loss : 0 ≤ c
  run : ∀ C d B, Δ ≤ C → ∃ H, 0 < H ∧ ∀ (F : Type) [Field F] [Fintype F] [Algebra k F]
    {x y : Wire} {T : Template F} (A : Attachment T) (L : BorderLimit F x y)
    (P : Bound) (p : Prices F) (r u v z payload : ℕ) (σ : ℝ),
    Start A L P p r b u v z payload d B n K H σ →
    Nonempty (Stop A L P p r u v z payload Δ Δ' C (C ^ e) n K H ρ c σ)

end Unification.OmegaNetworks.Rounds.Contraction
end

section
/-! # Growth of the control parameters in one contraction -/

namespace Unification.OmegaNetworks.Rounds.Contraction.Growth
open Assembly

def rate (n K H : ℕ) := n + K + 2 * H + 100

variable {F : Type} {T Y : Template F} {A : Attachment T} {A' : Attachment Y}
  {r z payload n K H : ℕ} (g : Growth A A' r z payload n K H)

private theorem height_le_pow {X : ℕ} (h : 2 ≤ X) (k : ℕ) : k ≤ X ^ k :=
  (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left h _)

include g in
private theorem base_bound :
    base A' r z payload ≤ 8 * (base A r z payload) ^ (n + K + H + 1) := by
  let X := base A r z payload
  let C := X ^ (n + K + H + 1)
  have hx : X = 100 + 2 ^ r + T.scheme.h + Nat.clog 2 (1 + z) + 2 ^ A.k + 2 ^ A.e +
      2 ^ T.scheme.e + payload + Nat.clog 2 (1 + T.scheme.ℓ + A.ℓ) := rfl
  have := Nat.two_pow_pos r
  have := Nat.two_pow_pos A.k
  have := Nat.two_pow_pos A.e
  have := Nat.two_pow_pos T.scheme.e
  have h2 : 2 ≤ X := by omega
  have hX : X ≤ C := Nat.le_pow (by omega)
  have hc : X ^ H ≤ C := Nat.pow_le_pow_right (by omega) (by omega)
  have hH := (height_le_pow h2 H).trans hc
  have hl : 1 + Y.scheme.ℓ + A'.ℓ ≤ (1 + T.scheme.ℓ + A.ℓ) * (C + 1) := by
    have h := g.labels
    change _ ≤ _ + X ^ H at h
    have ht := Nat.mul_le_mul_right (T.scheme.ℓ + A.ℓ) hH
    nlinarith only [h, ht, hc]
  have hlog : Nat.clog 2 (1 + Y.scheme.ℓ + A'.ℓ) ≤ X + C := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    apply hl.trans
    apply Nat.mul_le_mul
    · exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.lt_two_pow_self
  have hs : 2 ^ A'.k ≤ C := calc
    _ ≤ 2 ^ (A.k + n * r + K) := Nat.pow_le_pow_right (by decide) g.stations
    _ = 2 ^ A.k * (2 ^ r) ^ n * 2 ^ K := by rw [pow_add, pow_add, mul_comm n, pow_mul]
    _ ≤ X * X ^ n * X ^ K := by gcongr <;> omega
    _ ≤ _ := by rw [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have := g.height
  have := g.outer
  have := g.spans
  change base A' r z payload ≤ 8 * C
  unfold base
  omega

include g in
theorem base_le : base A' r z payload ≤ (base A r z payload) ^ (rate n K H) := by
  let X := base A r z payload
  have hx : 100 ≤ X := by unfold X base; grind
  apply g.base_bound.trans
  calc
    _ ≤ X * X ^ (n + K + H + 1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by unfold rate; omega)

include g in
theorem short_le : short A' r z payload ≤ (short A r z payload) ^ (rate n K H) := by
  let X := short A r z payload
  let C := X ^ (n + K + H + 1)
  have hx : 100 ≤ X := by unfold X short base; grind
  have hB : base A r z payload ≤ X := by unfold X short; omega
  have hL : T.scheme.ℓ + A.ℓ ≤ X := by unfold X short; omega
  have hc : X ^ H ≤ C := Nat.pow_le_pow_right (by omega) (by omega)
  have hp := (Nat.pow_le_pow_left hB H).trans hc
  have hH := (height_le_pow (by omega : 2 ≤ X) H).trans hc
  have ht : base A' r z payload ≤ 8 * C :=
    g.base_bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _))
  have hl := g.labels.trans (Nat.add_le_add (Nat.mul_le_mul hH hL) hp)
  have hcnt := g.counters.trans hp
  calc
    _ ≤ 10 * C + C * X := by unfold short; omega
    _ ≤ C * X ^ 2 := by
      rw [mul_comm 10, ← mul_add]
      exact Nat.mul_le_mul_left _ (by nlinarith only [hx])
    _ ≤ _ := by unfold C; rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by unfold rate; omega)

end Unification.OmegaNetworks.Rounds.Contraction.Growth
end

/-!
# Composing quantitative bounds for attached contractions

Growth of the host count is controlled by the number of block
coordinates consumed in the phase. For local work the bound stays
polynomial in the short records without the global address length.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Contraction.Growth
open Assembly

variable {F : Type} {x y : Wire} {T Y Z : Template F}
  {A : Attachment T} {A' : Attachment Y} {A'' : Attachment Z}
  {r z payload n K H n' K' H' : ℕ}

def join (n K H J : ℕ) := rate n K H * (J + 1) + J + H + 2

theorem add_le (n K H J : ℕ) : H + J ≤ join n K H J := by unfold join; omega

private theorem absorb {X u v k : ℕ} (h : 2 ≤ X) (hu : u < k) (hv : v < k) :
    X ^ u + X ^ v ≤ X ^ k := by
  have hp : 0 < X := by omega
  calc
    _ ≤ X ^ (k - 1) + X ^ (k - 1) := Nat.add_le_add
      (Nat.pow_le_pow_right hp (by omega)) (Nat.pow_le_pow_right hp (by omega))
    _ = X ^ (k - 1) * 2 := by omega
    _ ≤ X ^ (k - 1) * X := Nat.mul_le_mul_left _ h
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]

private theorem first (n K H J : ℕ) : H < join n K H J := by unfold join; omega

private theorem second (n K H J : ℕ) :
    rate n K H + (rate n K H + 1) * J < join n K H J := by
  simp only [join, add_mul, mul_add, mul_one, one_mul]
  omega

private theorem raised {X k : ℕ} (h : 2 ≤ X) : k ≤ X ^ k :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)

private theorem base_room (A : Attachment T) (r z payload : ℕ) :
    2 ≤ base A r z payload ∧ 2 ^ r ≤ base A r z payload := by
  unfold base
  have hk := Nat.two_pow_pos A.k
  have hr := Nat.two_pow_pos r
  have he := Nat.two_pow_pos A.e
  have hd := Nat.two_pow_pos T.scheme.e
  omega

private theorem short_room (A : Attachment T) (r z payload : ℕ) :
    2 ≤ short A r z payload ∧ 2 ^ r ≤ short A r z payload := by
  have := base_room A r z payload
  unfold short
  omega

theorem keys (g : Growth A A' r z payload n K H) (J : ℕ) :
    (short A r z payload) ^ H + (short A' r z payload) ^ J ≤ (short A r z payload) ^ (join n K H J) := by
  refine (Nat.add_le_add_left (Nat.pow_le_pow_left g.short_le J) _).trans ?_
  rw [← pow_mul]
  apply absorb (short_room A r z payload).1 (first ..)
  unfold join
  rw [mul_add]
  omega

theorem comp (g : Growth A A' r z payload n K H) (g' : Growth A' A'' r z payload n' K' H') :
    Growth A A'' r z payload (n + n') (K + K') (join n K H H') := by
  let X := base A r z payload
  let j := join n K H H'
  let p := rate n K H
  have hp : 2 ≤ X := (base_room A r z payload).1
  have ht : H + H' < j := by unfold j join; omega
  have hu : p * H' < j := by unfold j join p; rw [mul_add]; omega
  have hv : H' * H ≤ j := by
    have : H ≤ p := by unfold p rate; omega
    exact (Nat.mul_le_mul_left H' this).trans ((mul_comm H' p).trans_le hu.le)
  have hm : (base A' r z payload) ^ H' ≤ X ^ (p * H') := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left g.base_le H'
  refine ⟨?_, g.lower.trans g'.lower, ?_, g'.degree.trans (by omega), g'.full, g'.single,
    g'.spans.trans (by omega), ?_, ?_, g'.counters.trans
      (hm.trans (Nat.pow_le_pow_right (by omega) hu.le)), ?_⟩
  · have := g.height; have := g'.height; rw [add_mul]; omega
  · have := g.upper; have := g'.upper; rw [add_mul]; omega
  · have := g.stations; have := g'.stations; rw [add_mul]; omega
  · have := g.outer; have := g'.outer; omega
  · calc
      _ ≤ H' * (H * (T.scheme.ℓ + A.ℓ) + X ^ H) + X ^ (p * H') :=
        g'.labels.trans (Nat.add_le_add (Nat.mul_le_mul_left _ g.labels) hm)
      _ = (H' * H) * (T.scheme.ℓ + A.ℓ) + (H' * X ^ H + X ^ (p * H')) := by ring
      _ ≤ j * (T.scheme.ℓ + A.ℓ) + (X ^ (H + H') + X ^ (p * H')) := by
        rw [pow_add, mul_comm (X ^ H)]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hv)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (raised hp)) _)
      _ ≤ _ := Nat.add_le_add_left (absorb hp ht hu) _

private theorem sum_pow {X C j : ℕ} (hX : 2 ≤ X) (hj : 0 < j) :
    X ^ j + C ≤ (X + C) ^ (j + 1) :=
  (Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) (show C ≤ (X + C) ^ 1 by simp)).trans
    (absorb (by omega) (by omega) (by omega))

private theorem site_count {a b X : ℕ} (h : b ≤ a + n * r + K) (hX : 2 ≤ X) (hr : 2 ^ r ≤ X) :
    2 ^ b ≤ 2 ^ a * X ^ (rate n K H) := by
  calc
    _ ≤ 2 ^ (a + n * r + K) := Nat.pow_le_pow_right (by decide) h
    _ = 2 ^ a * ((2 ^ r) ^ n * 2 ^ K) := by rw [pow_add, pow_add, mul_comm n, pow_mul, mul_assoc]
    _ ≤ 2 ^ a * (X ^ n * X ^ K) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by unfold rate; omega))

private theorem pair_cost (g : Growth A A' r z payload n K H) (C J : ℕ) {a b : ℕ}
    (hab : b ≤ a + n * r + K) :
    2 ^ a * (short A r z payload + C) ^ H + 2 ^ b * (short A' r z payload + C) ^ J ≤
      2 ^ a * (short A r z payload + C) ^ (join n K H J) := by
  let X := short A r z payload + C
  let p := rate n K H
  obtain ⟨hh, ht⟩ := short_room A r z payload
  have hu : 2 ≤ X := by omega
  have hb : 2 ^ b ≤ 2 ^ a * X ^ p := site_count hab hu (by omega)
  have hs : short A' r z payload + C ≤ X ^ (p + 1) :=
    (Nat.add_le_add_right g.short_le _).trans (sum_pow hh (by unfold rate; omega))
  calc
    _ ≤ 2 ^ a * X ^ H + (2 ^ a * X ^ p) * (X ^ (p + 1)) ^ J :=
      Nat.add_le_add_left (Nat.mul_le_mul hb (Nat.pow_le_pow_left hs J)) _
    _ = 2 ^ a * (X ^ H + X ^ (p + (p + 1) * J)) := by rw [mul_add, pow_add X p ((p + 1) * J), pow_mul, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (absorb hu (first ..) (second ..))

theorem cost [Field F] (g : Growth A A' r z payload n K H) (J : ℕ) (p : Prices F) :
    size (x := x) (y := y) A p r z payload H + size (x := x) (y := y) A' p r z payload J ≤
      size (x := x) (y := y) A p r z payload (join n K H J) := by
  let C := 100 + p.w + p.w ^ p.power + p.W
  let X := 100 + payload + p.W
  have ha := pair_cost g C J g.upper
  have hb := pair_cost g p.W J (a := T.scheme.m + T.scheme.h) (b := Y.scheme.m + Y.scheme.h)
    (by have := g.height; have := g.upper; omega)
  have ht := absorb (show 2 ≤ X by omega) (first n K H J) (show J < join n K H J by unfold join; omega)
  have hc := Nat.mul_le_mul_left (wd x + wd y) ht
  rw [mul_add] at hc
  rw [add_comm (short A r z payload) C, add_comm (short A' r z payload) C] at ha
  dsimp only [X, C] at hc ha
  dsimp only [size]
  omega

end Unification.OmegaNetworks.Rounds.Contraction.Growth
end

/-! The cost of packing host records is linear in the transported width. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Payload.Script
open Coloring Transcript

def cost (m k m' k' p w v c c' : ℕ) :=
  50000 * (k + k' + 2) * (c + c' + (2 ^ m + 2 ^ m') * (v + (101 + m + m' + w + k') ^ 60) + 2 ^ (m + p) * (m' + p))

variable {m V k m' V' k' p w n v c c' : ℕ}

private theorem bound (ha : (item w p n).width ≤ v) :
    rawCost m V k m' V' k' p w n v c c' ≤ cost m k m' k' p w v c c' := by
  let K := k + k' + 2
  let N := 2 ^ m + 2 ^ m'
  let B := (101 + m + m' + w + k') ^ 60
  let X := c + c' + N * (v + B) + 2 ^ (m + p) * (m' + p)
  let I := (item w p n).width
  let C := Fintype.card (Slot (2 ^ m) V k)
  let C' := Fintype.card (Slot (2 ^ m') V' k')
  let a := (Fragments.Input w p n).width
  let P := (PeerLayout.input m m' p w).width
  have hi : I = a + w := by simp only [I, a, Format.width_pair, Format.width_addr]
  have hv : N * I ≤ N * (v + B) := Nat.mul_le_mul_left _ (ha.trans (Nat.le_add_right _ _))
  have hs : (Script m m' p w n).width ≤ X := by
    have e : (Script m m' p w n).width = N * I + 2 ^ (m + p) * (m' + p) := by
      simp only [Script, PeerLayout.input, PeerLayout.lengths, I, Fragments.Input,
        Format.width_pair, Format.width_vec, Format.width_addr, N]
      ring
    rw [e]
    unfold X
    omega
  have hP : P ≤ X := by
    rw [Format.width_pair] at hs
    exact (Nat.le_add_right _ _).trans hs
  have hf : (first m m' p w n).width ≤ 3 * X := by
    have e : (first m m' p w n).width = N * (w + I) + P := by
      simp only [first, Redistribute.input, Format.width_pair, Format.width_vec, Format.width_addr, N, I, P]
      ring
    rw [e]
    have hb : N * (w + I) ≤ 2 * X := calc
      _ ≤ N * (2 * I) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (hv.trans (by unfold X; omega))
    omega
  have hb : C + C' ≤ K * N := by
    unfold C C' N
    rw [mul_add]
    exact Nat.add_le_add ((Transcript.card_slots ..).trans (Nat.mul_le_mul_right _ (by omega)))
      ((Transcript.card_slots ..).trans (Nat.mul_le_mul_right _ (by omega)))
  have hh : (C + C') * (I + B) ≤ K * X := calc
    _ ≤ (K * N) * (v + B) := Nat.mul_le_mul hb (Nat.add_le_add_right ha _)
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by unfold X; omega)
  have hrec : ((payloadBank m V k m' V' k').records w p n).width = (C + C') * a := by
    simp only [Bank.records, Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    change Fintype.card (Slot (2 ^ m) V k ⊕ Slot (2 ^ m') V' k') * a = _
    rw [Fintype.card_sum]
  have hmove : (moved m V k m' V' k' p w n).width = (C + C') * I + P := by
    simp only [I, C, C', P, moved, Format.width_pair, Redistribute.output, Fmt.width_pi, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, add_mul]
  have hstage : (staged m V k m' V' k' p w n).width = (C + C') * a + (P + C' * w) := by
    unfold staged
    rw [Format.width_pair, hrec, Format.width_pair, Fmt.width_pi]
    simp only [Format.width_addr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rfl
  have hpow : (100 + (w + k' + 1)) ^ 2 ≤ B :=
    (Nat.pow_le_pow_left (by omega : 100 + (w + k' + 1) ≤ 101 + m + m' + w + k') _).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hr (l b c₀ : ℕ) (hl : l ≤ m + m') (hn : 2 ^ l ≤ N) (hb : b + 1 ≤ K) (hc : c₀ ≤ c + c') :
      Redistribute.cost l b w v c₀ ≤ 10000 * (K * X) := by
    have hp : (101 + l + w) ^ 60 ≤ B := Nat.pow_le_pow_left (by omega) _
    have hle : Redistribute.budget l w v ≤ N * (v + B) := Nat.mul_le_mul hn (Nat.add_le_add_left hp v)
    unfold Redistribute.cost
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hb ((Nat.add_le_add hc hle).trans (Nat.le_add_right _ _)))
  have hr₁ := hr m k c (by omega) (Nat.le_add_right _ _) (by omega) (by omega)
  have hr₂ := hr m' k' c' (by omega) (Nat.le_add_left _ _) (by omega) (by omega)
  have hX : X ≤ K * X := Nat.le_mul_of_pos_left _ (by omega)
  have hsize : cost m k m' k' p w v c c' = 50000 * (K * X) := mul_assoc ..
  unfold rawCost
  rw [hsize, hrec, hstage, hmove]
  have he := Nat.mul_le_mul_left C' hpow
  rw [hi] at hh ⊢
  linarith only [he, hh, hr₁, hr₂, hX, hP, hf, hs, Nat.zero_le (C * w), Nat.zero_le (C' * w),
    Nat.zero_le (C * B), Nat.zero_le (C' * B), Nat.zero_le ((C + C') * a), Nat.zero_le (K * X)]

theorem realize {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (ht : Radix.Tag F m v c) (ht' : Radix.Tag F m' v c')
    (ha : (item w p n).width ≤ v) :
    Map F u L (Script m m' p w n) (Out m V k m' V' k' p w n) pack (cost m k m' k' p w v c c') :=
  (build hu ht ht' ha).mono (bound ha)

end Unification.OmegaNetworks.Assembly.Payload.Script
end

/-! # Correctness criteria on logical host records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Payload.Script

open Coloring
open scoped Classical
variable {m V k m' V' k' d p w n : ℕ} {x : Payload m V k} {y : Payload m' V' k'}
  {M : Traffic x y d} {hd : d ≤ 2 ^ p} {q : (Script m m' p w n).obj}

structure Bounds (z : (Fragments.Input w p n).obj) : Prop where
  inside : ∀ i, let a := z.2 i
    a.2.1.val + a.2.2.1.val ≤ (z.1 a.1).val
  apart : ∀ i j t, (z.2 i).1 = (z.2 j).1 →
    Intervals.covers (z.2 i).2 t → Intervals.covers (z.2 j).2 t → j = i

def At (z : B n → (Fragments.Entry w p).obj) (port : B p) (pos value : ℕ) : Prop :=
  ∃ i, (z i).1 = port ∧ Intervals.covers (z i).2 pos ∧
    (z i).2.2.2.val + (pos - (z i).2.1.val) = value

structure Valid (M : Traffic x y d) (hd : d ≤ 2 ^ p) (q : (Script m m' p w n).obj) : Prop where
  peer : PeerLayout.Fits M hd q.1
  left : ∀ s, Bounds (q.1.1.1.2 s, q.2.1 s)
  right : ∀ s, Bounds (q.1.1.2.2 s, q.2.2 s)
  send : ∀ e j, At (q.2.1 (M.src e).1) ((M.src e).2.castLE hd) j.val (M.send e j).val
  get : ∀ e j, At (q.2.2 (M.dst e).1) ((M.dst e).2.castLE hd) j.val (M.get e j).val

theorem Valid.pieces (h : Valid M hd q) : M.links.Pieces hd (pack q).1 := by
  let t := pack (V := V) (k := k) (V' := V') (k' := k') q
  have hempty : Bounds (empty w p n) := by
    constructor
    · simp [empty]
    · simp [Intervals.covers, empty]
  have hs (s) : Bounds (t.1 s) := by
    unfold t
    rcases s with s | s
    · cases he : x.seat.read s with
      | none => rw [empty_source h.peer s he]; exact hempty
      | some a => rw [(x.seat.valid _ _).mp he, source h.peer a]; exact h.left a
    · cases he : y.seat.read s with
      | none => rw [empty_destination h.peer s he]; exact hempty
      | some a => rw [(y.seat.valid _ _).mp he, destination h.peer a]; exact h.right a
  refine ⟨fits h.peer, fun s => (hs s).inside, fun s => (hs s).apart, ?_⟩
  rintro ⟨e, _|_⟩ j
  · change At (t.1 (.inl (x.seat.write (M.src e).1))).2 ((M.src e).2.castLE hd) j.val (M.send e j).val
    unfold t
    rw [source h.peer]
    exact h.send _ _
  · change At (t.1 (.inr (y.seat.write (M.dst e).1))).2 ((M.dst e).2.castLE hd) j.val (M.get e j).val
    unfold t
    rw [destination h.peer]
    exact h.get _ _

def decode (hd : d ≤ 2 ^ p) : (Script m m' p w n).obj →
    (PeerLayout.S m V k m' V' k' d).control.obj := command hd ∘ pack

theorem Valid.represents (h : Valid M hd q) : M.links.Represents (decode hd q) :=
  Script.represents hd M h.peer h.pieces

theorem Valid.carries (h : Valid M hd q) (a : (Fmt.payload m V k).obj) (b : (Fmt.payload m' V' k').obj) :
    (PeerLayout.S m V k m' V' k' d).Carries (decode hd q) a b ↔ M.links.Matches a b :=
  Bank.Links.Represents.carries M.links h.represents a b

theorem decode_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} {v c c' : ℕ}
    (hu : 3 ≤ u) (hd : d ≤ 2 ^ p) (ht : Radix.Tag F m v c) (ht' : Radix.Tag F m' v c')
    (ha : (item w p n).width ≤ v) :
    Map F u L (Script m m' p w n) (PeerLayout.S m V k m' V' k' d).control
      (decode hd) (cost m k m' k' p w v c c' + commandCost m V k m' V' k' d p w n) := by
  have h := realize (V := V) (V' := V') (k := k) (k' := k') (L := L) hu ht ht' ha
  have hc := command_net (m := m) (m' := m') (V := V) (V' := V') (k := k) (k' := k')
    (w := w) (n := n) hd (F := F) (L := L) hu
  unfold decode
  exact h.comp hc

end Unification.OmegaNetworks.Assembly.Payload.Script
end

/-! The positive spans of each contact partition its channel positions. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan
open Coloring Finset

variable {w p n : ℕ} (x : (Input w p n).obj)

abbrev port (i : B n) := (x i).1
abbrev len (i : B n) := (x i).2.1.val
abbrev pos (i : B n) := (x i).2.2.1
abbrev offset (i : B n) := (x i).2.2.2.val
def extent (c : B p) := ((pack x).1 c).val
def start (i : B n) := ((pack x).2 i).2.1.val

def Unique : Prop := ∀ i j, 0 < len x i → 0 < len x j →
  port x i = port x j → pos x i = pos x j → i = j

theorem inside (hx : Fits x) (i : B n) : start x i + len x i ≤ extent x (port x i) := by
  rw [start, starts _ hx, extent, lengths _ hx]
  let f := univ.filter fun j => port x j = port x i ∧ pos x j < pos x i
  change (∑ j ∈ f, len x j) + len x i ≤ _
  rw [add_comm, ← sum_insert (by simp [f] : i ∉ f)]
  exact sum_le_sum_of_subset (insert_subset (by simp) (by
    intro j hj
    simpa using (mem_filter.mp hj).2.1))

theorem earlier_le (hx : Fits x) {i j : B n} (hc : port x i = port x j)
    (ho : pos x i < pos x j) : start x i + len x i ≤ start x j := by
  rw [start, start, starts _ hx, starts _ hx]
  let f := univ.filter fun u => port x u = port x i ∧ pos x u < pos x i
  change (∑ u ∈ f, len x u) + len x i ≤ _
  rw [add_comm, ← sum_insert (by simp [f] : i ∉ f)]
  refine sum_le_sum_of_subset (insert_subset (mem_filter.mpr ⟨mem_univ _, hc, ho⟩) ?_)
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.1.trans hc, (mem_filter.mp hu).2.2.trans ho⟩

theorem bounds (hx : Fits x) (hu : Unique x) : Payload.Script.Bounds (pack x) := by
  refine ⟨inside _ hx, fun i j t h hi hj => ?_⟩
  change port x i = port x j at h
  change start x i ≤ t ∧ t < start x i + len x i at hi
  change start x j ≤ t ∧ t < start x j + len x j at hj
  rcases lt_trichotomy (pos x i) (pos x j) with hlt|he|hgt
  · have := earlier_le x hx h hlt
    omega
  · exact (hu _ _ (by omega) (by omega) h he).symm
  · have := earlier_le x hx h.symm hgt
    omega

abbrev Block (c : B p) := Σ i : {i // port x i = c}, Fin (len x i.val)

def index (hx : Fits x) (c : B p) (i : Block x c) : Fin (extent x c) :=
  ⟨start x i.1.val + i.2.val, (Nat.add_lt_add_left i.2.isLt _).trans_le
    ((inside x hx _).trans_eq (congrArg (extent x) i.1.2))⟩

theorem index_covers (hx : Fits x) (c : B p) (i : Block x c) :
    Intervals.covers ((pack x).2 i.1.val).2 (index x hx c i).val :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.2.isLt _⟩

theorem index_bijective (hx : Fits x) (hu : Unique x) (c : B p) :
    Function.Bijective (index x hx c) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    have ha := index_covers x hx c ⟨i, a⟩
    have hb := index_covers x hx c ⟨j, b⟩
    rw [he] at ha
    have eq : j = i := Subtype.ext ((bounds x hx hu).apart i.val j.val _ (i.2.trans j.2.symm) ha hb)
    subst j
    have h := congrArg Fin.val he
    have : a = b := Fin.ext (Nat.add_left_cancel h)
    rw [this]
  · simp only [Block, Fintype.card_sigma, Fintype.card_fin]
    rw [extent, lengths _ hx]
    exact (sum_subtype _ (by simp) (len x)).symm

def channel (hx : Fits x) (hu : Unique x) (c : B p) : Block x c ≃ Fin (extent x c) :=
  Equiv.ofBijective (index x hx c) (index_bijective x hx hu c)

end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-! Local bank conditions for one side of a payload transfer. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan

open Coloring Finset
variable {E : Type} {m V k d p w n : ℕ}

abbrev Rows (m w p n : ℕ) := B m → (Input w p n).obj

def name (hd : d ≤ 2 ^ p) (place : E ↪ B m × Fin d) (e : E) := (place e).2.castLE hd

def size (hd : d ≤ 2 ^ p) (place : E ↪ B m × Fin d) (x : Rows m w p n) (e : E) :=
  extent (x (place e).1) (name hd place e)

structure Side (u : Payload m V k) (hd : d ≤ 2 ^ p) (place : E ↪ B m × Fin d)
    (x : Rows m w p n) : Prop where
  fits : ∀ b, Fits (x b)
  unique : ∀ b, Unique (x b)
  bound : ∀ b i, 0 < len (x b) i → offset (x b) i + len (x b) i ≤ u.length b
  apart : ∀ b i j a t, a < len (x b) i → t < len (x b) j →
    offset (x b) i + a = offset (x b) j + t → i = j
  assigned : ∀ b i, 0 < len (x b) i → ∃ e, (place e).1 = b ∧ name hd place e = port (x b) i

def Covers (u : Payload m V k) (x : Rows m w p n) : Prop :=
  ∀ b t, t < u.length b → ∃ i a, a < len (x b) i ∧ offset (x b) i + a = t

/-- A particular occurrence of a bit on a contact. -/
def Hit (x : (Input w p n).obj) (c : B p) (t z : ℕ) : Prop :=
  ∃ i a, port x i = c ∧ a < len x i ∧ start x i + a = t ∧ offset x i + a = z

namespace Hit
variable {x : (Input w p n).obj} {c : B p} {t z z' : ℕ}

theorem at_bit (h : Hit x c t z) : Payload.Script.At (pack x).2 c t z := by
  obtain ⟨i, a, hc, ha, rfl, rfl⟩ := h
  refine ⟨i, hc, ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ha _⟩, ?_⟩
  change offset x i + (start x i + a - start x i) = _
  omega

theorem determined (hx : Fits x) (hu : Unique x) (h : Hit x c t z) (h' : Hit x c t z') : z = z' := by
  obtain ⟨i, hi, ht, he⟩ := h.at_bit
  obtain ⟨j, hj, ht', he'⟩ := h'.at_bit
  have hij := (bounds x hx hu).apart i j t (hi.trans hj.symm) ht ht'
  subst j
  exact he.symm.trans he'

end Hit

namespace Side

variable {u : Payload m V k} {hd : d ≤ 2 ^ p} {place : E ↪ B m × Fin d} {x : Rows m w p n}
    (h : Side u hd place x)

include h in
theorem filled (e : E) (t : Fin (size hd place x e)) :
    ∃ v : Fin (u.length (place e).1), Hit (x (place e).1) (name hd place e) t.val v.val := by
  let Y := x (place e).1
  let c := name hd place e
  obtain ⟨⟨i, a⟩, ha⟩ := (index_bijective Y (h.fits _) (h.unique _) c).2 t
  have hb := (Nat.add_lt_add_left a.isLt (offset Y i.val)).trans_le
    (h.bound _ _ (Nat.zero_lt_of_lt a.isLt))
  exact ⟨⟨_, hb⟩, i.val, a.val, i.2, a.isLt, congrArg Fin.val ha, rfl⟩

include h in
theorem separate {e e' : E} {a b v : ℕ} (he : (place e).1 = (place e').1)
    (ha : Hit (x (place e).1) (name hd place e) a v)
    (hb : Hit (x (place e').1) (name hd place e') b v) : e = e' ∧ a = b := by
  rw [he] at ha
  obtain ⟨i, k, hi, hk, ht, hu⟩ := ha
  obtain ⟨j, l, hj, hl, ht', hu'⟩ := hb
  have hij := h.apart _ _ _ _ _ hk hl (hu.trans hu'.symm)
  subst j
  have hn : name hd place e = name hd place e' := hi.symm.trans hj
  have hkl : k = l := Nat.add_left_cancel (hu.trans hu'.symm)
  have hv := congrArg Fin.val hn
  exact ⟨place.injective (Prod.ext he (Fin.ext hv)), by rw [← ht, ← ht', hkl]⟩

def point (e : E) : Fin (size hd place x e) ↪ Fin (u.length (place e).1) where
  toFun t := (h.filled e t).choose
  inj' := by
    intro a b he
    have ha := (h.filled e a).choose_spec
    have hb := (h.filled e b).choose_spec
    change (h.filled e a).choose = (h.filled e b).choose at he
    rw [he] at ha
    exact Fin.ext (h.separate rfl ha hb).2

theorem spec (e : E) (t : Fin (size hd place x e)) :
    Hit (x (place e).1) (name hd place e) t.val (h.point e t).val :=
  (h.filled e t).choose_spec

theorem used (e : E) (i : B n) (hi : port (x (place e).1) i = name hd place e)
    (a : ℕ) (ha : a < len (x (place e).1) i) :
    ∃ t : Fin (size hd place x e), t.val = start (x (place e).1) i + a ∧
      (h.point e t).val = offset (x (place e).1) i + a := by
  let t := index _ (h.fits _) _ ⟨⟨i, hi⟩, ⟨a, ha⟩⟩
  exact ⟨t, rfl, Hit.determined (h.fits _) (h.unique _) (h.spec e t) ⟨i, a, hi, ha, rfl, rfl⟩⟩

include h in
theorem occupied (b : B m) (c : B p) (hc : 0 < extent (x b) c) :
    ∃ e, (place e).1 = b ∧ name hd place e = c := by
  obtain ⟨⟨i, a⟩, _⟩ := (index_bijective _ (h.fits b) (h.unique b) c).2 ⟨0, hc⟩
  obtain ⟨e, he, hi⟩ := h.assigned b i.val (Nat.zero_lt_of_lt a.isLt)
  exact ⟨e, he, hi.trans i.2⟩

theorem onto (hc : Covers u x) (j : u.Bit) :
    ∃ e t, (⟨(place e).1, h.point e t⟩ : u.Bit) = j := by
  obtain ⟨b, ⟨t, ht⟩⟩ := j
  obtain ⟨i, a, ha, rfl⟩ := hc b t ht
  obtain ⟨e, rfl, he⟩ := h.assigned b i (Nat.zero_lt_of_lt ha)
  obtain ⟨j, _, hj⟩ := h.used e i he.symm a ha
  exact ⟨e, j, congrArg (Sigma.mk _) (Fin.ext hj)⟩

end Side
end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-! Pairing spans by order gives the same offsets at both ends. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan
open Coloring Finset

variable {w p n : ℕ} (x : (Input w p n).obj)

def amount (c : B p) (o : B n) := ∑ i with port x i = c ∧ pos x i = o, len x i

theorem amount_pos (c : B p) (o : B n) (h : 0 < amount x c o) :
    ∃ i, 0 < len x i ∧ port x i = c ∧ pos x i = o := by
  obtain ⟨i, hi, he⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨i, Nat.pos_of_ne_zero he, (mem_filter.mp hi).2⟩

theorem amount_at (hu : Unique x) (i : B n) (hi : 0 < len x i) :
    amount x (port x i) (pos x i) = len x i := by
  refine sum_eq_single i (fun j hj hn => ?_) (by simp)
  obtain ⟨hc, ho⟩ := (mem_filter.mp hj).2
  by_contra! hz
  exact hn (hu _ _ (Nat.pos_of_ne_zero hz) hi hc ho)

private theorem grouped (c : B p) (s : Finset (B n)) :
    ∑ j ∈ s, amount x c j = ∑ i with port x i = c ∧ pos x i ∈ s, len x i := by
  simpa only [amount, filter_filter] using
    sum_fiberwise_eq_sum_filter (univ.filter (fun i => port x i = c)) s (pos x) (len x)

theorem extent_eq (h : Fits x) (c : B p) : extent x c = ∑ j, amount x c j := by
  rw [extent, lengths _ h, grouped]
  simp only [mem_univ, and_true]

theorem start_eq_sum (h : Fits x) (i : B n) :
    start x i = ∑ j ∈ Iio (pos x i), amount x (port x i) j := by
  rw [start, starts _ h, grouped]
  simp only [mem_Iio]

variable {E : Type} {m V k m' V' k' d : ℕ}

def Match (hd : d ≤ 2 ^ p) (src : E ↪ B m × Fin d) (dst : E ↪ B m' × Fin d)
    (x : Rows m w p n) (y : Rows m' w p n) : Prop :=
  ∀ e o, amount (x (src e).1) (name hd src e) o = amount (y (dst e).1) (name hd dst e) o

variable {hd : d ≤ 2 ^ p} {src : E ↪ B m × Fin d} {dst : E ↪ B m' × Fin d}
    {x : Rows m w p n} {y : Rows m' w p n} {u : Payload m V k} {v : Payload m' V' k'}
    (hx : Side u hd src x) (hy : Side v hd dst y) (h : Match hd src dst x y)

include hx hy h in
theorem Match.size_eq (e : E) : size hd src x e = size hd dst y e := by
  unfold size
  rw [extent_eq _ (hx.fits _), extent_eq _ (hy.fits _)]
  exact sum_congr rfl fun j _ => h e j

structure Paired (hd : d ≤ 2 ^ p) (src : E ↪ B m × Fin d) (dst : E ↪ B m' × Fin d)
    (x : Rows m w p n) (y : Rows m' w p n) (e : E) (i j : B n) : Prop where
  source : port (x (src e).1) i = name hd src e
  target : port (y (dst e).1) j = name hd dst e
  order : pos (x (src e).1) i = pos (y (dst e).1) j
  left : 0 < len (x (src e).1) i
  right : 0 < len (y (dst e).1) j

include hx hy h in
theorem Match.aligned {e : E} {i j : B n} (hp : Paired hd src dst x y e i j) :
    len (x (src e).1) i = len (y (dst e).1) j ∧ start (x (src e).1) i = start (y (dst e).1) j := by
  constructor
  · rw [← amount_at _ (hx.unique _) i hp.left, ← amount_at _ (hy.unique _) j hp.right,
      hp.source, hp.target, hp.order]
    exact h _ _
  · rw [start_eq_sum _ (hx.fits _), start_eq_sum _ (hy.fits _), hp.source, hp.target, hp.order]
    exact sum_congr rfl fun j _ => h e j

include hx h in
theorem Match.partner {e : E} {i : B n} (hc : port (x (src e).1) i = name hd src e)
    (hi : 0 < len (x (src e).1) i) : ∃ j, Paired hd src dst x y e i j := by
  have he := amount_at _ (hx.unique _) i hi
  rw [hc, h] at he
  obtain ⟨j, hj, hc', ho⟩ := amount_pos _ _ _ (he.symm ▸ hi)
  exact ⟨j, hc, hc', ho.symm, hi, hj⟩

end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-! Construct actual payload transfers from matched local span lists. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan
open Coloring

variable {E : Type} {w p n m V k m' V' k' d : ℕ}
variable {hd : d ≤ 2 ^ p} {src : E ↪ B m × Fin d} {dst : E ↪ B m' × Fin d}
    {x : Rows m w p n} {y : Rows m' w p n} {u : Payload m V k} {v : Payload m' V' k'}
    (hx : Side u hd src x) (hy : Side v hd dst y) (h : Match hd src dst x y) (hc : Covers v y)

def traffic : Payload.Traffic u v d where
  E := E
  src := src
  dst := dst
  length := size hd src x
  send := hx.point
  get e := (finCongr (h.size_eq hx hy e)).toEmbedding.trans (hy.point e)
  disjoint_send e e' i j he hv := hx.separate he (hx.spec e i) (hv.symm ▸ hx.spec e' j)
  disjoint_get e e' i j he hv := by
    let i' := i.cast (h.size_eq hx hy e)
    let j' := j.cast (h.size_eq hx hy e')
    change (hy.point e i').val = (hy.point e' j').val at hv
    exact hy.separate he (hy.spec e i') (hv.symm ▸ hy.spec e' j')
  covers j := by
    obtain ⟨e, t, ht⟩ := hy.onto hc j
    exact ⟨e, t.cast (h.size_eq hx hy e).symm, ht⟩

def assemble (u : B m → B w) (v : B m' → B w) (x : Rows m w p n) (y : Rows m' w p n)
    (peer : B (m + p) → B (m' + p)) : (Payload.Script m m' p w n).obj :=
  ((((u, fun i => (pack (x i)).1), (v, fun i => (pack (y i)).1)), peer),
    (fun i => (pack (x i)).2), (fun i => (pack (y i)).2))

theorem valid (a : B m → B w) (b : B m' → B w) (peer : B (m + p) → B (m' + p))
    (ha : ∀ i, (a i).val = u.length i) (hb : ∀ i, (b i).val = v.length i)
    (hp : ∀ e, 0 < size hd src x e → peer (PeerLayout.post hd (src e)) = PeerLayout.post hd (dst e)) :
    Payload.Script.Valid (traffic hx hy h hc) hd (assemble a b x y peer) := by
  refine ⟨⟨ha, hb, fun _ => rfl, fun e => (h.size_eq hx hy e).symm,
    hx.occupied, hy.occupied, hp⟩, fun _ => bounds _ (hx.fits _) (hx.unique _),
    fun _ => bounds _ (hy.fits _) (hy.unique _), fun e j => (hx.spec e j).at_bit,
    fun e j => (hy.spec e (j.cast (h.size_eq hx hy e))).at_bit⟩

theorem get_of_paired {e : E} {i j : B n} (hp : Paired hd src dst x y e i j) {a : ℕ}
    (ha : a < len (x (src e).1) i) :
    ∃ t : Fin ((traffic hx hy h hc).length e), t.val = start (x (src e).1) i + a ∧
      ((traffic hx hy h hc).send e t).val = offset (x (src e).1) i + a ∧
      ((traffic hx hy h hc).get e t).val = offset (y (dst e).1) j + a := by
  obtain ⟨he, hs⟩ := h.aligned hx hy hp
  obtain ⟨t, ht, hu⟩ := hx.used e i hp.source a ha
  obtain ⟨r, hr, hv⟩ := hy.used e j hp.target a (ha.trans_eq he)
  have eq : t.cast (h.size_eq hx hy e) = r := Fin.ext (ht.trans (by rw [hs, hr]))
  refine ⟨t, ht, hu, ?_⟩
  change (hy.point e (t.cast (h.size_eq hx hy e))).val = _
  rwa [eq]

theorem transmission (e : E) (t : Fin ((traffic hx hy h hc).length e)) :
    ∃ i j a, Paired hd src dst x y e i j ∧ a < len (x (src e).1) i ∧
      ((traffic hx hy h hc).send e t).val = offset (x (src e).1) i + a ∧
      ((traffic hx hy h hc).get e t).val = offset (y (dst e).1) j + a := by
  obtain ⟨i, a, hp, ha, ht, _⟩ := hx.spec e t
  obtain ⟨j, hj⟩ := h.partner hx hp (Nat.zero_lt_of_lt ha)
  obtain ⟨r, hr, hs, hg⟩ := get_of_paired hx hy h hc hj ha
  rw [show t = r from Fin.ext (ht.symm.trans hr.symm)]
  exact ⟨i, j, a, hj, ha, hs, hg⟩

/-- This equivalence applies to bit equality and to arbitrary predicates
on the two bank addresses. -/
theorem carries_iff (P : E → ℕ → ℕ → Prop) :
    (∀ e t, P e ((traffic hx hy h hc).send e t).val ((traffic hx hy h hc).get e t).val) ↔
      ∀ e i j, Paired hd src dst x y e i j → ∀ a, a < len (x (src e).1) i →
        P e (offset (x (src e).1) i + a) (offset (y (dst e).1) j + a) := by
  constructor
  · intro H e i j hp a ha
    obtain ⟨t, _, hs, hg⟩ := get_of_paired hx hy h hc hp ha
    rw [← hs, ← hg]
    exact H e t
  · intro H e t
    obtain ⟨i, j, a, hp, ha, hs, hg⟩ := transmission hx hy h hc e t
    rw [hs, hg]
    exact H _ _ _ hp _ ha

end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-! # Verifying a command against the two named exterior boundaries -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)
  {V k V' k' : ℕ} (hx : S.Fits x V k) (hy : U.Fits y V' k')

def transferTo := S.transfer U hx hy (p.boundary ∘ q.boundary.symm)

theorem transfer_named (i : slots a ⊕ slots b) :
    p.transferTo q hx hy (U.index y hy (q.boundary i)) = S.index x hx (p.boundary i) := by
  simp only [transferTo, transfer, Function.comp_apply, Equiv.symm_apply_apply]

variable {l w n : ℕ} (cmd : (Payload.Script S.m U.m l w n).obj)

def Supplies : Prop :=
  ∃ M : Payload.Traffic (S.payload x hx) (U.payload y hy) (2 ^ l),
    Payload.Script.Valid M le_rfl cmd ∧ ∀ e t, p.transferTo q hx hy (M.target e t) = M.source e t

variable {p q hx hy cmd}
local notation "Z" => PeerLayout.S S.m V k U.m V' k' (2 ^ l)

theorem Supplies.carries (hs : p.Supplies q hx hy cmd) (i : Val a) (j : Val b)
    (out : (Fmt.payload U.m V' k').obj) :
    (Z).Carries (Payload.Script.decode le_rfl cmd) (S.store x hx (p.exterior i j)) out ↔
      U.store y hy (q.exterior i j) = out := by
  obtain ⟨M, hv, he⟩ := hs
  have hp : (p.exterior i j ∘ (S.index x hx).symm) ∘ p.transferTo q hx hy =
      q.exterior i j ∘ (U.index y hy).symm := by
    funext z
    obtain ⟨t, rfl⟩ := (U.index y hy).surjective z
    obtain ⟨k, rfl⟩ := q.boundary.surjective t
    simp only [Function.comp_apply, transfer_named, Equiv.symm_apply_apply, exterior_boundary]
  unfold store
  exact (hv.carries _ _).trans ((M.matches_iff _ he _ _).trans (by rw [hp, eq_comm]))

end Unification.OmegaNetworks.Assembly.Scheme.Presentation
end

/-! # Compiling endpoint words for a fixed list of payload contacts -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan
open Coloring
open scoped Classical

abbrev Ports (m m' : ℕ) (E D : Format) := Format.pair (.vec m E) (.vec m' D)

variable {m m' w p n : ℕ} (q : B (m + p) → B (m' + p))
local notation "I" => entries w p n
local notation "R" => Row w p n
local notation "S" => Payload.Script m m' p w n

def organize (x : (Ports m m' R R).obj) : (S).obj :=
  ((((fun i => (x.1 i).1, fun i => (x.1 i).2.1), (fun i => (x.2 i).1, fun i => (x.2 i).2.1)), q),
    (fun i => (x.1 i).2.2), (fun i => (x.2 i).2.2))

def emit (x : (Ports m m' I I).obj) : (S).obj :=
  assemble (total ∘ x.1) (total ∘ x.2) (offsets ∘ x.1) (offsets ∘ x.2) q

def emitCost (m m' w p n : ℕ) :=
  (2 ^ m + 2 ^ m') * (2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140) +
    ((Ports m m' (Row w p n) (Row w p n)).width + 34 * (Payload.Script m m' p w n).width)

private theorem send (F : Type) [Field F] : Circuit F (Ports m m' R R) S (organize q)
    ((Ports m m' R R).width + 34 * (S).width) := by
  apply Window.Tile.project_const
  rintro ((((⟨i, j⟩|⟨i, j⟩)|(⟨i, j⟩|⟨i, j⟩))|⟨i, j⟩)|⟨i, j⟩|⟨i, j⟩)
  · exact .inl ⟨.inl (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr (m' + p)).code (q i) j, fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr (.inr j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr j)), fun _ => rfl⟩

theorem emit_net (F : Type) [Field F] :
    Circuit F (Ports m m' I I) S (emit q) (emitCost m m' w p n) := by
  let M := 2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140
  obtain ⟨k, hk, he⟩ := cheap_entries F w p n
  have make : Circuit F I R compile M := hk.mono (by unfold M; omega)
  have both := (Circuit.map _ (fun _ : B m => make)).par (Circuit.map _ (fun _ : B m' => make))
  have go := both.comp (send (w := w) (n := n) q F)
  have equal : (organize q ∘ Prod.map (fun (x : (Format.vec m I).obj) i => compile (x i))
    (fun (x : (Format.vec m' I).obj) i => compile (x i))) = emit q := rfl
  rw [equal] at go
  simpa only [emitCost, add_mul] using go

end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-!
# Returning length declarations to a parent host

Append a query for each key after all the children's messages. The
first row of each key is a live message if present and an empty query
otherwise. A separate tag excludes zero-length declarations.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan.Scatter
open Coloring

abbrev Family (w z n : ℕ) := Format.vec z (entries w z n)
abbrev depth (z n : ℕ) := 1 + (z + n)
abbrev Key (n : ℕ) := Format.pair .bit (.addr n)

variable {z n w : ℕ}

def address : B (depth z n) ≃ B 1 × B z × B n :=
  (Assembly.Match.rowIndex 1 (z + n)).trans ((Equiv.refl _).prodCongr (Assembly.Match.rowIndex z n))

def query (i : B n) : B (depth z n) := address.symm (1, 0, i)

def body (x : (Family w z n).obj) (t : B (depth z n)) : (header w z n).obj :=
  let a := address t
  if a.1 = 0 then (a.2.1, (x a.2.1 a.2.2).2) else (0, 0, a.2.2)

def mark (t : B (depth z n)) (v : (header w z n).obj) : (Key n).obj :=
  (if (address t).1 = 0 then decide (v.2.1 = 0) else false, v.2.2)

def keys (x : (Family w z n).obj) := (Key n).keys (fun t => mark t (body x t))

def run (x : (Family w z n).obj) (i : B n) := body x (groupFirst (keys x) (query i))

private theorem first_key (x : (Family w z n).obj) (i : B n) :
    let t := groupFirst (keys x) (query i)
    mark t (body x t) = (false, i) := by
  have h := (Key n).serial.injective (first_spec (keys x) (query i)).1
  exact h.trans (by simp [mark, query, body])

theorem origin (x : (Family w z n).obj) (i : B n) (hi : 0 < (run x i).2.1.val) :
    ∃ c j, 0 < (x c j).2.1.val ∧ (x c j).2.2 = i ∧ run x i = (c, (x c j).2) := by
  let t := groupFirst (keys x) (query i)
  change 0 < (body x t).2.1.val at hi
  by_cases he : (address t).1 = 0
  · have hk : (body x t).2.2 = i := congrArg Prod.snd (first_key x i)
    simp only [body, he, ite_true] at hi hk
    exact ⟨_, _, hi, hk, ite_eq_left he⟩
  · simp [body, he] at hi

theorem positive (x : (Family w z n).obj) (c : B z) (j : B n)
    (hj : 0 < (x c j).2.1.val) : 0 < (run x (x c j).2.2).2.1.val := by
  let i := (x c j).2.2
  let t := groupFirst (keys x) (query i)
  let r : B (depth z n) := address.symm (0, c, j)
  have hn : (x c j).2.1 ≠ 0 := (show 0 < (x c j).2.1 from hj).ne'
  have eq : keys x r = keys x (query i) := by
    simp [keys, Format.keys, r, query, mark, body, hn, i]
  have hle : t ≤ r := (first_spec _ _).2 _ eq
  have he : (address t).1 = 0 := by
    by_contra he
    apply hle.not_gt
    rw [← address.symm_apply_apply t]
    exact (Scheme.rowIndex_lt _ _).mpr (.inl (pos_iff_ne_zero.mpr he))
  have hk : (mark t (body x t)).1 = false := congrArg Prod.fst (first_key x i)
  simp only [mark, he, ite_true, decide_eq_false_iff_not] at hk
  exact (show 0 < (body x t).2.1 from pos_iff_ne_zero.mpr hk)

end Unification.OmegaNetworks.Assembly.SpanPlan.Scatter
end

/-! # Moving old exterior spans to subintervals of new exterior spans -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)
  {z w n : ℕ}

abbrev Entries (m w z n : ℕ) := B m → (entries w z n).obj

/-- A single contact carries all bits assigned to a given child. The
physical rows at both ends use the old row index as their pairing key. -/
structure Spec (child : B U.m ≃ B S.m × B z) (shift : S.Span → U.Span)
    (skip : S.Span → ℕ) (left right : S.Span → B n)
    (send : Entries S.m w z n) (take : Entries U.m w z n) : Prop where
  parent : ∀ t, 0 < S.borderLen x t → (child (shift t).1.1).1 = t.1.1
  bits : ∀ i, let u := (p.boundary i).val; let v := (q.boundary i).val
    v.1 = shift u.1 ∧ v.2.val = skip u.1 + u.2.val
  ordered : ∀ t t', 0 < S.borderLen x t → 0 < S.borderLen x t' →
    t.1.1 = t'.1.1 → S.spanOrd t < S.spanOrd t' → left t < left t'
  merged : ∀ t t', 0 < S.borderLen x t → 0 < S.borderLen x t' →
    (shift t).1.1 = (shift t').1.1 → right t < right t' →
    U.spanOrd (shift t) < U.spanOrd (shift t') ∨
      (shift t = shift t' ∧ skip t + S.borderLen x t ≤ skip t')
  source : ∀ t, 0 < S.borderLen x t →
    let a := send t.1.1 (left t)
    a.1 = (child (shift t).1.1).2 ∧ a.2.1.val = S.borderLen x t ∧ a.2.2 = left t
  target : ∀ t, 0 < S.borderLen x t →
    let a := take (shift t).1.1 (right t)
    a.1 = 0 ∧ a.2.1.val = S.borderLen x t ∧ a.2.2 = left t
  sourceCover : ∀ v i, 0 < (send v i).2.1.val →
    ∃ t, 0 < S.borderLen x t ∧ t.1.1 = v ∧ left t = i
  targetCover : ∀ v i, 0 < (take v i).2.1.val →
    ∃ t, 0 < S.borderLen x t ∧ (shift t).1.1 = v ∧ right t = i

end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-! # Comparing the physical span order with the logical bank order -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring Finset
open scoped Classical

namespace SpanPlan
variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj}
  {a b : Wire} {G : Diagram F a b} (p : S.Presentation r G) {z w n : ℕ}

abbrev Edge (a b : Wire) := slots a ⊕ slots b
abbrev here (i : Edge a b) := S.owner r (p.boundary i)
abbrev span (i : Edge a b) := (p.boundary i).val.1
abbrev sub (i : Edge a b) := (p.boundary i).val.2.val

structure Tiles (x : Entries S.m w z n) (row : Edge a b → B n) (off : Edge a b → ℕ) : Prop where
  bound : ∀ i, off i < (x (here p i) (row i)).2.1.val
  full : ∀ v j k, k < (x v j).2.1.val → ∃ i, here p i = v ∧ row i = j ∧ off i = k
  apart : ∀ i j, here p i = here p j → row i = row j → off i = off j → i = j
  sorted : ∀ i j, here p i = here p j → row i < row j ∨ row i = row j ∧ off i < off j →
    S.spanOrd (span p i) < S.spanOrd (span p j) ∨ span p i = span p j ∧ sub p i < sub p j

namespace Tiles
variable {p} {x : Entries S.m w z n} {row : Edge a b → B n} {off : Edge a b → ℕ}
  (h : Tiles p x row off) (v : B S.m)

private def orig (i : S.fiber r v) := p.boundary.symm i.val
private theorem local_host (i : S.fiber r v) : here p (orig (p:=p) v i) = v := by
  simp only [here, orig, Equiv.apply_symm_apply]; exact i.property

private abbrev L (x : Entries S.m w z n) (i : B n) := (x v i).2.1.val

private def tile : S.fiber r v ≃ Σ i : B n, Fin (L v x i) := by
  let g (i : S.fiber r v) := orig (p:=p) v i
  have host (i) : here p (g i) = v := local_host v i
  let f (i : S.fiber r v) : Σ j, Fin (L v x j) :=
    ⟨row (g i), ⟨off (g i), by simpa only [host] using h.bound (g i)⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j eq
    have e := h.apart (g i) (g j) ((host i).trans (host j).symm)
      (congrArg Sigma.fst eq) (congrArg (fun a => a.2.val) eq)
    exact Subtype.ext (p.boundary.symm.injective e)
  · rintro ⟨j, k⟩
    obtain ⟨i, hi, hj, hk⟩ := h.full _ _ k.val k.isLt
    refine ⟨⟨p.boundary i, hi⟩, ?_⟩
    apply Sigma.ext
    · simpa only [f, g, orig, Equiv.symm_apply_apply] using hj
    · apply (Fin.heq_ext_iff (by simp [f, g, orig, hj])).mpr
      simpa only [f, g, orig, Equiv.symm_apply_apply] using hk

include h in
theorem total_eq : (∑ i, (x v i).2.1.val) = S.load r v := by
  simpa only [Fintype.card_sigma, Fintype.card_fin, Scheme.load] using (Fintype.card_congr (h.tile v)).symm

variable {V k : ℕ} (hs : S.Fits r V k)

omit [Field F] in
private theorem index_lt (i j : S.exposed r) (hh : S.owner r i = S.owner r j)
    (ho : S.spanOrd i.val.1 < S.spanOrd j.val.1 ∨ i.val.1 = j.val.1 ∧ i.val.2.val < j.val.2.val) :
    (S.index r hs i).2.val < (S.index r hs j).2.val := by
  rw [S.index_val, S.index_val, hh]
  rcases ho with ho|⟨eq, hij⟩
  · have less : S.spanIndex i.val.1 < S.spanIndex j.val.1 := by
      change (Match.rowIndex _ _).symm
        ((Match.rowIndex S.h S.k).symm i.val.1.1.2, i.val.1.2) <
        (Match.rowIndex _ _).symm ((Match.rowIndex S.h S.k).symm j.val.1.1.2, j.val.1.2)
      simp [Scheme.spanOrd, Scheme.row, Scheme.rowIndex_lt, Prod.ext_iff] at ho ⊢
      tauto
    have small (u : S.exposed r) : u.val.2.val < S.extent r (S.owner r u) (S.spanIndex u.val.1) := by
      simp [Scheme.extent, Scheme.owner, u.property]
    have hi := small i
    rw [hh] at hi
    exact Routing.offset_lt (S.extent r (S.owner r j)) Fin.val
      (u := ⟨_, ⟨_, hi⟩⟩) (z := ⟨_, ⟨_, small j⟩⟩) less
  · rw [congrArg S.spanIndex eq]
    exact Nat.add_lt_add_left hij _

include h in
theorem ordinal (a : Edge a b) :
    (S.index r hs (p.boundary a)).2.val =
      (∑ j with j < row a, (x (here p a) j).2.1.val) + off a := by
  let v := here p a
  let e := (h.tile v).trans ((Routing.pack (L v x) Fin.val
    (fun _ _ _ _ he => Fin.ext he)).trans (finCongr (h.total_eq v)))
  let f (q : S.fiber r v) := orig (p:=p) v q
  have key (i j : S.fiber r v) (hi : e i < e j) :
      row (f i) < row (f j) ∨ row (f i) = row (f j) ∧ off (f i) < off (f j) := by
    rcases lt_trichotomy (row (f i)) (row (f j)) with lt|eq|gt
    · exact .inl lt
    · change Routing.offset (L v x) Fin.val (row (f i)) + off (f i) <
        Routing.offset (L v x) Fin.val (row (f j)) + off (f j) at hi
      exact .inr ⟨eq, by rw [eq] at hi; omega⟩
    · exact (hi.not_gt (Routing.offset_lt (L v x) Fin.val (u := h.tile v j) (z := h.tile v i) gt)).elim
  let idx (i : S.fiber r v) : Fin (S.load r v) :=
    ⟨(S.index r hs i.val).2.val, by
      have hb := (S.index r hs i.val).2.isLt
      change _ < S.load r (S.owner r i.val) at hb
      rwa [i.property] at hb⟩
  have mono : StrictMono (idx ∘ e.symm) := by
    intro i j hij
    let u := e.symm i
    let w := e.symm j
    have ho := h.sorted (f u) (f w) ((local_host v u).trans (local_host v w).symm)
      (key u w (by simpa [u, w] using hij))
    have ea (t : S.fiber r v) : p.boundary (f t) = t.val := p.boundary.apply_symm_apply _
    change (S.index r hs u.val).2.val < (S.index r hs w.val).2.val
    apply index_lt hs _ _ (u.property.trans w.property.symm)
    unfold span sub at ho
    rwa [ea u, ea w] at ho
  let i : S.fiber r v := ⟨p.boundary a, rfl⟩
  have he := congrFun mono.eq_id (e i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] at he
  have hi := congrArg Fin.val he
  change _ = (∑ j with j < row (f i), (x v j).2.1.val) + off (f i) at hi
  rwa [show f i = a from p.boundary.symm_apply_apply a] at hi

end Tiles
end SpanPlan
end Unification.OmegaNetworks.Assembly
end
