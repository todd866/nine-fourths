-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceMatching

open Unification.OmegaNetworks.Compression.Rounds

section
/-! # Local replacement of a stack of identical tables -/

namespace Unification.OmegaNetworks.Compression.Rounds.Stack

/-- All copies of each original exterior port meet one named vertex.
There is room for one more adjacency when joining devices. -/
structure Device {F : Type} [Field F] (T : Table F) (t : ℕ) where
  diagram : Diagram F (copies T.1 (2 ^ t)) (copies T.2.1 (2 ^ t))
  eval : diagram.eval = (BatchDescent.Stack.tensor T (2 ^ t)).2.2
  name : Transcript.Ports T ↪ diagram.V
  external : ∀ p : Transcript.Ports (BatchDescent.Stack.tensor T (2 ^ t)),
    Packing.portEnd diagram p = name ((BatchDescent.Stack.pin T (2 ^ t)) p).2
  adj : diagram.V → Finset diagram.V
  sym : ∀ v w, w ∈ adj v → v ∈ adj w
  degree : ∀ v, (adj v).card ≤ 4
  linked : ∀ e, diagram.target e ∈ adj (diagram.source e)
  loopless : ∀ e, diagram.source e ≠ diagram.target e
  arity : ∀ v, diagram.arity v ≤ 4 * 2 ^ t
  size : Fintype.card diagram.V ≤ 4 * (1 + wd T.1 + wd T.2.1) * (t + 1)

end Unification.OmegaNetworks.Compression.Rounds.Stack
end

/-!
# Joining the station devices of a replicated network

The local graph contributes at most four neighbors. Distinct port
names leave at most one further neighbor on the original network.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Stack
open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h t n : ℕ}
  (G : Diagram F a b) (f : ∀ v, Device (G.table v) t) (c : Cell h × Fin (2 ^ t) ≃ Fin n)

abbrev built := (BatchDescent.Stack.gathered G c).plug (fun v => (f v.2).diagram)

abbrev Location := Σ v, (f v).diagram.V

namespace Device

def endpoint : G.End ↪ Location G f :=
  G.portEquiv.symm.toEmbedding.trans ((Function.Embedding.refl G.V).sigmaMap fun v => (f v).name)

theorem exact_value : (built G f c).eval = power G.eval n :=
  ((BatchDescent.Stack.gathered G c).eval_plug _ (fun v => (f v.2).eval)).trans
    ((BatchDescent.Stack.eval_gathered G c).trans (G.eval_replicate c))

def place : (built G f c).V ≃ Location G f × Cell h where
  toFun z := (⟨z.1.2, z.2⟩, z.1.1)
  invFun z := ⟨(z.2, z.1.1), z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def partner (z : Location G f) :=
  if h : ∃ e, endpoint G f e = z then endpoint G f (other G h.choose) else z

theorem partner_end (e : G.End) :
    partner G f (endpoint G f e) = endpoint G f (other G e) := by
  have he : ∃ d, endpoint G f d = endpoint G f e := ⟨e, rfl⟩
  simp only [partner, dite_eq_left he, (endpoint G f).injective he.choose_spec]

theorem partner_involution : Function.Involutive (partner G f) := by
  intro z
  by_cases he : ∃ e, endpoint G f e = z
  · obtain ⟨e, rfl⟩ := he
    rw [partner_end, partner_end]
    rcases e with (i|e)|(j|e) <;> rfl
  · have eq : partner G f z = z := dite_eq_right he
    rw [eq, eq]

def neighbors (z : Location G f) : Finset (Location G f) :=
  insert (partner G f z) (((f z.1).adj z.2).image (Sigma.mk z.1))

theorem sym_neighbors (v w : Location G f) (h : w ∈ neighbors G f v) :
    v ∈ neighbors G f w := by
  rcases mem_insert.mp h with rfl | h
  · exact mem_insert.mpr (.inl (partner_involution G f v).symm)
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact mem_insert_of_mem (mem_image_of_mem (Sigma.mk v.1) ((f v.1).sym _ _ hx))

theorem neighbors_bound (v : Location G f) : (neighbors G f v).card ≤ 5 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ((f v.1).degree _)) 1)

theorem outer_source (i : Cell h) (j : Fin (2 ^ t)) (e : G.E) :
    place G f c ((built G f c).source (.inl ((i, j), e))) = (endpoint G f (.inl (.inr e)), i) := by
  let p := G.src.symm (.inr e)
  let k := (Diagonal.port (G.table p.1).1 (2 ^ t)).symm (j, p.2)
  change ((⟨p.1, portEnd (f p.1).diagram (.inl k)⟩ : Location G f), i) =
    (⟨p.1, (f p.1).name (.inl p.2)⟩, i)
  rw [(f p.1).external]
  simp [BatchDescent.Stack.pin, k]

theorem outer_target (i : Cell h) (j : Fin (2 ^ t)) (e : G.E) :
    place G f c ((built G f c).target (.inl ((i, j), e))) = (endpoint G f (.inr (.inr e)), i) := by
  let p := G.dst.symm (.inr e)
  let k := (Diagonal.port (G.table p.1).2.1 (2 ^ t)).symm (j, p.2)
  change ((⟨p.1, portEnd (f p.1).diagram (.inr k)⟩ : Location G f), i) =
    (⟨p.1, (f p.1).name (.inr p.2)⟩, i)
  rw [(f p.1).external]
  simp [BatchDescent.Stack.pin, k]

theorem wires (e : (built G f c).E) :
    let p := place G f c ((built G f c).source e)
    let q := place G f c ((built G f c).target e)
    q.2 = p.2 ∧ q.1 ∈ neighbors G f p.1 := by
  rcases e with ⟨⟨i, j⟩, e⟩ | ⟨⟨i, v⟩, e⟩
  · rw [outer_source, outer_target]
    exact ⟨rfl, mem_insert.mpr (.inl (partner_end G f (.inl (.inr e))).symm)⟩
  · exact ⟨rfl, mem_insert_of_mem (mem_image_of_mem (Sigma.mk v) ((f v).linked e))⟩

theorem built_loopless (e : (built G f c).E) :
    (built G f c).source e ≠ (built G f c).target e := by
  intro he
  rcases e with ⟨⟨i, j⟩, e⟩ | ⟨⟨i, v⟩, e⟩
  · have eq := congrArg (place G f c) he
    rw [outer_source, outer_target] at eq
    cases (endpoint G f).injective (congrArg Prod.fst eq)
  · exact (f v).loopless e (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

theorem location_bound : Fintype.card (Location G f) ≤ 4 * G.cost * (t + 1) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ v, 4 * (1 + G.arity v) * (t + 1) :=
      sum_le_sum fun v _ => by simpa [Diagram.arity, add_assoc] using (f v).size
    _ = _ := by rw [Diagram.cost, mul_sum, sum_mul]

abbrev board : Board F (copies a n) (copies b n) h where
  V := Location G f
  diagram := built G f c
  place := place G f c
  one := (place G f c).injective
  adj := neighbors G f
  sym := sym_neighbors G f
  edge := wires G f c
  charge _ := 4 * (2 : ℝ) ^ t
  cover z := by
    change ((f z.1.2).diagram.arity z.2 : ℝ) ≤ _
    exact_mod_cast (f z.1.2).arity z.2

theorem seats_bound : (board G f c).seats ≤ 4 * G.cost * (t + 1) * 2 ^ h :=
  Nat.mul_le_mul_right _ (location_bound G f)

theorem ready {D : ℕ} {θ : ℝ} (hD : 8 ≤ D) (hθ : θ ≤ 4) :
    (board G f c).Ready 5 D (2 ^ t) (16 * (2 : ℝ) ^ t * (board G f c).seats) θ := by
  have size : Fintype.card (built G f c).V = (board G f c).seats := by
    rw [Fintype.card_congr (place G f c), Fintype.card_prod, card_cell]
    rfl
  refine ⟨neighbors_bound G f, ?_, ?_, ?_⟩
  · change (∑ _ : (built G f c).V, 4 * (2 : ℝ) ^ t) ≤ _
    rw [sum_const, card_univ, size, nsmul_eq_mul, mul_comm]
    gcongr; norm_num
  · change (∑ _ : (built G f c).V, (4 * (2 : ℝ) ^ t) ^ 2) ≤ _
    rw [sum_const, card_univ, size, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · intro v
    change 4 * (2 : ℝ) ^ t ≤ _ ∧ (_ ∨ θ * _ ≤ 4 * (2 : ℝ) ^ t)
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨?_, .inr (mul_le_mul_of_nonneg_right hθ (by positivity))⟩
    have hD' : (8 : ℝ) ≤ D := by exact_mod_cast hD
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t]

end Device
end Unification.OmegaNetworks.Compression.Rounds.Stack
end

/-!
# Transposing the copies of a single table

Store every copy at layer zero. Route its bits to the final layer,
where each port of the table has one vertex shared by all copies.
The equality constraints have one solution for every exterior input.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Stack
open Finset Packing Transcript BatchDescent.Stack
open scoped Classical

variable {F : Type} [Field F] {T : Table F} {t : ℕ}

namespace Butterfly

private abbrev dim (T : Table F) (_ : Unit) := Nat.clog 2 (wd T.1 + wd T.2.1)
private abbrev Site (T : Table F) (t : ℕ) := Node (t := t) (dim T)
private abbrev Pin (T : Table F) (t : ℕ) := Ports (tensor T (2 ^ t))
private abbrev Link (T : Table F) (t : ℕ) := Fin t × Pin T t

private def idx (t : ℕ) : Fin (2 ^ t) ≃ Cell t := Fintype.equivOfCardEq (by simp [Cell])

private def addr (T : Table F) : Ports T ↪ Σ j, Cell (dim T j) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Ports, Fintype.card_sum, card_slots, Fintype.card_sigma, card_cell, dim, sum_const,
      card_univ, Fintype.card_unit, one_smul]
    exact Nat.le_pow_clog (by decide) _))

private def terminal (T : Table F) (t : ℕ) : Ports T ↪ Site T t :=
  ⟨fun p => (addr T p, Fin.last t), fun _ _ h => (addr T).injective (congrArg Prod.fst h)⟩

variable (hd : ∀ j, dim T j ≤ t)

private def loc (k : Fin (t + 1)) (p : Pin T t) : Site T t :=
  Node.atLayer hd k (idx t (pin T _ p).1) (addr T (pin T _ p).2)

private def base (i : Fin (2 ^ t)) : Site T t := Node.start hd () (idx t i)

private theorem first (i : Fin (2 ^ t)) (p : Ports T) :
    loc hd 0 ((pin T _).symm (i, p)) = base hd i := by
  simp only [loc, Equiv.apply_symm_apply, Node.layer_zero, base]

private theorem last (p : Pin T t) : loc hd (Fin.last t) p = terminal T t ((pin T _ p).2) := by
  rw [loc, Node.layer_last]; rfl

private def code (k : Fin (t + 1)) (p : Pin T t) : Cell t :=
  Node.residue k.val (addr T (pin T _ p).2).1 (idx t (pin T _ p).1) (addr T (pin T _ p).2).2

private theorem unique {i j : Fin (t + 1)} {p q : Pin T t}
    (hl : loc hd i p = loc hd j q) (hc : code i p = code j q) : i = j ∧ p = q := by
  obtain ⟨hk, hx, hp⟩ := Node.layer_inj hd hl hc
  exact ⟨hk, (pin T _).injective (Prod.ext ((idx t).injective hx) ((addr T).injective hp))⟩

/-- At each layer there are at most as many bits at one site as copies.
Residual addresses distinguish bits with the same layer address. -/
private theorem capacity {X : Type} [Fintype X]
    (f : X → Pin T t) (hf : Function.Injective f)
    (k : Fin t → Fin (t + 1)) (hk : Function.Injective k) (v : Site T t) :
    Fintype.card {q : X ⊕ Link T t // Sum.elim (fun x => loc hd (Fin.last t) (f x))
      (fun e => loc hd (k e.1) e.2) q = v} ≤ 2 * 2 ^ t := by
  let key : X ⊕ Link T t → Cell t ⊕ Cell t := Sum.elim
    (fun x => .inl (code (Fin.last t) (f x))) (fun e => .inr (code (k e.1) e.2))
  refine le_trans ?_ (show Fintype.card (Cell t ⊕ Cell t) ≤ 2 * 2 ^ t by simp [two_mul, Cell])
  refine Fintype.card_le_of_injective (fun q => key q.val) ?_
  rintro ⟨x | e, hx⟩ ⟨y | j, hy⟩ h
  · exact Subtype.ext (congrArg Sum.inl (hf (unique hd (hx.trans hy.symm) (Sum.inl.inj h)).2))
  · cases h
  · cases h
  · obtain ⟨ha, hp⟩ := unique hd (hx.trans hy.symm) (Sum.inr.inj h)
    exact Subtype.ext (congrArg Sum.inr (Prod.ext (hk ha) hp))

private def src : slots (copies T.1 (2 ^ t)) ⊕ Link T t → Site T t :=
  Sum.elim (fun i => loc hd (Fin.last t) (.inl i)) (fun e => loc hd e.1.castSucc e.2)

private def dst : slots (copies T.2.1 (2 ^ t)) ⊕ Link T t → Site T t :=
  Sum.elim (fun i => loc hd (Fin.last t) (.inr i)) (fun e => loc hd e.1.succ e.2)

private abbrev X (T : Table F) (t : ℕ) := slots (copies T.1 (2 ^ t)) ⊕ Link T t → Bool
private abbrev Y (T : Table F) (t : ℕ) := slots (copies T.2.1 (2 ^ t)) ⊕ Link T t → Bool

private def read (x : X T t) (y : Y T t) (k : Fin (t + 1)) (p : Pin T t) : Bool :=
  Fin.lastCases (Sum.elim (x ∘ Sum.inl) (y ∘ Sum.inl) p) (fun k => x (.inr (k, p))) k

private def weight (v : Site T t) (x : X T t) (y : Y T t) : F :=
  if ∀ e : Link T t, dst hd (.inr e) = v → y (.inr e) = read x y e.1.succ e.2 then
    ∏ i ∈ univ.filter (fun i => base hd i = v),
      sample T (fun p => read x y 0 ((pin T _).symm (i, p)))
  else 0

private theorem local_weight : Diagram.Local (src hd) (dst hd) (weight hd) := by
  intro v x y x' y' hx hy
  have hr (k : Fin (t + 1)) (p : Pin T t) (h : loc hd k p = v) :
      read x y k p = read x' y' k p := by
    induction k using Fin.lastCases with
    | last =>
      simp only [read, Fin.lastCases_last]
      cases p with
      | inl i => exact hx (.inl i) h
      | inr i => exact hy (.inl i) h
    | cast k =>
      simp only [read, Fin.lastCases_castSucc]
      exact hx (.inr (k, p)) h
  have hc : (∀ e : Link T t, dst hd (.inr e) = v → y (.inr e) = read x y e.1.succ e.2) ↔
      (∀ e : Link T t, dst hd (.inr e) = v → y' (.inr e) = read x' y' e.1.succ e.2) := by
    refine forall_congr' fun e => imp_congr_right fun he => ?_
    rw [hy _ he, hr _ _ he]
  simp only [weight, hc]
  split
  · refine prod_congr rfl fun i hi => congrArg (sample T) (funext fun p => ?_)
    exact hr _ _ ((first hd i p).trans (mem_filter.mp hi).2)
  · rfl

private abbrev network := Diagram.ofLocal (src hd) (dst hd) (weight hd)

private theorem evaluate : (network hd).eval = (tensor T (2 ^ t)).2.2 := by
  funext x y
  let f : Pin T t → Bool := Sum.elim (bits (copies T.1 (2 ^ t)) x) (bits (copies T.2.1 (2 ^ t)) y)
  let z₀ : Link T t → Bool := fun e => f e.2
  let val (z : Link T t → Bool) := read (Sum.elim (bits (copies T.1 (2 ^ t)) x) z) (Sum.elim (bits (copies T.2.1 (2 ^ t)) y) z)
  have end_val (z) (p) : val z (Fin.last t) p = f p := by
    simp only [val, read, Fin.lastCases_last]
    cases p <;> rfl
  have before (z) (i : Fin t) (p) : val z i.castSucc p = z (i, p) := by
    simp [val, read]
  have good (k : Fin (t + 1)) (p) : val z₀ k p = f p := by
    induction k using Fin.lastCases with
    | last => exact end_val _ _
    | cast k => exact before z₀ k p
  have forced (z : Link T t → Bool) (h : ∀ e, z e = val z e.1.succ e.2) : z = z₀ := by
    funext ⟨k, p⟩
    have eq (i : Fin (t + 1)) : val z i p = f p := by
      induction i using Fin.reverseInduction with
      | last => exact end_val _ _
      | cast i ih => exact (before z i p).trans ((h (i, p)).trans ih)
    exact (h (k, p)).trans (eq k.succ)
  have hw (v) (z : Link T t → Bool) : (network hd).vertex x y z v =
      if ∀ e, dst hd (.inr e) = v → z e = val z e.1.succ e.2 then
        ∏ i ∈ univ.filter (fun i => base hd i = v),
          sample T (fun p => val z 0 ((pin T _).symm (i, p))) else 0 :=
    Diagram.vertex_ofLocal _ _ _ (local_weight hd) x y z v
  unfold Diagram.eval
  rw [sum_eq_single z₀]
  · have ht (v) : (network hd).vertex x y z₀ v =
        ∏ i ∈ univ.filter (fun i => base hd i = v),
          sample T (fun p => f ((pin T _).symm (i, p))) := by
      rw [hw, ite_eq_left (fun e _ => (good _ _).symm)]
      simp only [good]
    simp_rw [ht]
    rw [prod_fiberwise, ←sample_tensor]
    simp only [sample, f, Function.comp_def, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
  · intro z _ hne
    have h : ¬∀ e, z e = val z e.1.succ e.2 := fun h => hne (forced z h)
    push Not at h
    obtain ⟨e, he⟩ := h
    refine prod_eq_zero (mem_univ (dst hd (.inr e))) ?_
    rw [hw, ite_eq_right (fun h => he (h e rfl))]
  · simp

private theorem arity (v : Site T t) : (network hd).arity v ≤ 4 * 2 ^ t := by
  rw [Diagram.arity_ofLocal]
  have h₁ := capacity hd Sum.inl Sum.inl_injective Fin.castSucc (Fin.castSucc_injective _) v
  have h₂ := capacity hd Sum.inr Sum.inr_injective Fin.succ (Fin.succ_injective _) v
  convert! Nat.add_le_add h₁ h₂ using 1 <;> first | omega | congr! 3

omit [Field F] in
private theorem size (T : Table F) (t : ℕ) :
    Fintype.card (Site T t) ≤ 4 * (1 + wd T.1 + wd T.2.1) * (t + 1) := by
  simp only [Site, Node, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, card_cell, dim,
    sum_const, card_univ, Fintype.card_unit, one_smul]
  apply Nat.mul_le_mul_right
  by_cases h : wd T.1 + wd T.2.1 = 0
  · simp only [h, Nat.clog_zero_right, pow_zero]; omega
  · exact (Transcript.pow_clog_le_twice (Nat.pos_of_ne_zero h)).trans (by omega)

private def make : Device T t where
  diagram := network hd
  eval := evaluate hd
  name := terminal T t
  external p := by cases p <;> exact last hd _
  adj v := (Node.links v).filter (fun w => v ∈ Node.links w)
  sym _ _ hw := mem_filter.mpr ⟨(mem_filter.mp hw).2, (mem_filter.mp hw).1⟩
  degree v := (card_filter_le ..).trans (Node.links_card v)
  linked e := mem_filter.mpr
    ⟨Node.layer_link hd _ _ (.inl rfl) _ _, Node.layer_link hd _ _ (.inr rfl) _ _⟩
  loopless e he := by
    have := congrArg (fun v : Site T t => v.2.val) he
    change e.1.val = e.1.val + 1 at this
    omega
  arity := arity hd
  size := size T t

end Butterfly

/-- Replace one stacked table, preserving the copy order on every port. -/
theorem device (T : Table F) (t : ℕ) (_ht : 0 < t) (bound : wd T.1 + wd T.2.1 ≤ 2 ^ t) :
    Nonempty (Device T t) :=
  ⟨Butterfly.make (fun _ => Nat.clog_le_of_le_pow bound)⟩

end Unification.OmegaNetworks.Compression.Rounds.Stack
end

/-!
# Spans inside one local butterfly

Parallel wires in a fixed direction form one span. The exterior bits
at a device terminal form another span, ordered by stack index. All
numbering in this file uses only the device of a single input table.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Stack.Device
open Assembly Coloring Transcript Packing Finset
open scoped Classical

variable {F : Type} [Field F] {T : Table F} {t : ℕ} (D : Device T t)
local notation "G" => D.diagram

def pair (e : (G).E) := ((G).source e, (G).target e)
abbrev Link := Set.range D.pair
def link (e : (G).E) : D.Link := ⟨D.pair e, e, rfl⟩

abbrev Line := (D.Link × Bool) ⊕ Ports T

def site : D.Line → (G).V
  | .inl (e, b) => cond b e.val.2 e.val.1
  | .inr p => D.name p

def side : D.Line → Bool
  | .inl (_, b) => b
  | .inr p => p.isRight

def width : D.Line → ℕ
  | .inl (e, _) => Fintype.card {i // D.link i = e}
  | .inr _ => 2 ^ t

theorem width_pos (l : D.Line) : 0 < D.width l := by
  rcases l with ⟨e, b⟩|p
  · obtain ⟨i, hi⟩ := e.property
    exact Fintype.card_pos_iff.mpr ⟨⟨i, Subtype.ext hi⟩⟩
  · exact Nat.two_pow_pos _

def bundle : (G).E ≃ Σ e : D.Link, Fin (Fintype.card {i // D.link i = e}) :=
  (Equiv.sigmaFiberEquiv D.link).symm.trans (Equiv.sigmaCongrRight fun _ => Fintype.equivFin _)

abbrev Bit := Σ l, Fin (D.width l)

def inside (e : (G).E) (b : Bool) : (G).End := cond b (.inr (.inr e)) (.inl (.inr e))

def decode : D.Bit → (G).End
  | ⟨.inl (e, b), i⟩ => D.inside (D.bundle.symm ⟨e, i⟩) b
  | ⟨.inr p, i⟩ => boundaryEnd (G) ((BatchDescent.Stack.pin T _).symm (i, p))

def internal (e : (G).E) (b : Bool) : D.Bit := ⟨.inl (D.link e, b), (D.bundle e).2⟩

def externalPin (p : Ports (BatchDescent.Stack.tensor T (2 ^ t))) : D.Bit :=
  let q := BatchDescent.Stack.pin T (2 ^ t) p
  ⟨.inr q.2, q.1⟩

def encode : (G).End → D.Bit
  | .inl (.inl p) => D.externalPin (.inl p)
  | .inr (.inl p) => D.externalPin (.inr p)
  | .inl (.inr e) => D.internal e false
  | .inr (.inr e) => D.internal e true

@[simp] theorem encode_inside (e : (G).E) (b : Bool) : D.encode (D.inside e b) = D.internal e b := by
  cases b <;> rfl

@[simp] theorem encode_boundary (p : Ports (BatchDescent.Stack.tensor T (2 ^ t))) :
    D.encode (boundaryEnd (G) p) = D.externalPin p := by cases p <;> rfl

private theorem decode_internal (e : (G).E) (b : Bool) : D.decode (D.internal e b) = D.inside e b :=
  congrArg (fun k => D.inside k b) (D.bundle.symm_apply_apply e)

private theorem decode_outer (p : Ports (BatchDescent.Stack.tensor T (2 ^ t))) :
    D.decode (D.externalPin p) = boundaryEnd (G) p :=
  congrArg (boundaryEnd (G)) ((BatchDescent.Stack.pin T _).symm_apply_apply p)

def codec : (G).End ≃ D.Bit where
  toFun := D.encode
  invFun := D.decode
  left_inv
    | .inl (.inl p) => D.decode_outer (.inl p)
    | .inr (.inl p) => D.decode_outer (.inr p)
    | .inl (.inr e) => D.decode_internal e false
    | .inr (.inr e) => D.decode_internal e true
  right_inv q := by
    rcases q with ⟨⟨e, b⟩|p, i⟩
    · rw [decode, encode_inside]
      exact congrArg (fun p => (⟨.inl (p.1, b), p.2⟩ : D.Bit)) (D.bundle.apply_symm_apply ⟨e, i⟩)
    · rw [decode, encode_boundary]
      exact congrArg (fun q => (⟨.inr q.2, q.1⟩ : D.Bit))
        ((BatchDescent.Stack.pin T _).apply_symm_apply (i, p))

theorem site_codec (e : (G).End) : D.site (D.codec e).1 = (G).station e := by
  rcases e with (i|e)|(i|e)
  · exact (D.external (.inl i)).symm
  · rfl
  · exact (D.external (.inr i)).symm
  · rfl

theorem side_codec (e : (G).End) : D.side (D.codec e).1 = e.isRight := by
  rcases e with (i|e)|(i|e) <;> rfl

end Unification.OmegaNetworks.Compression.Rounds.Stack.Device
end

/-! # Constantly many span names per butterfly station -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Stack.Device
open Assembly Coloring Transcript Packing Finset
open scoped Classical

variable {F : Type} [Field F] {T : Table F} {t : ℕ} (D : Device T t)
local notation "G" => D.diagram

private def neighbor (v : (G).V) : ↥(D.adj v) ↪ Fin 4 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using D.degree v))

private def number (v w : (G).V) := if h : w ∈ D.adj v then D.neighbor v ⟨w, h⟩ else 0

private theorem number_inj {v w x y : (G).V} (hw : w ∈ D.adj v) (hy : y ∈ D.adj x)
    (he : v = x) (hn : D.number v w = D.number x y) : w = y := by
  subst x
  simp only [number, dite_eq_left hw, dite_eq_left hy] at hn
  exact congrArg Subtype.val ((D.neighbor _).injective hn)

theorem linked_at (c : D.Link) : c.val.2 ∈ D.adj c.val.1 := by
  obtain ⟨e, he⟩ := c.property
  rw [← he]; exact D.linked e

private def code : Option (Bool × Fin 4) ↪ B 4 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simp))

def slot : D.Line → B 4
  | .inl (c, b) => code (some (b, D.number (D.site (.inl (c, b))) (D.site (.inl (c, !b)))))
  | .inr _ => code none

theorem slot_inj {x y : D.Line} (hv : D.site x = D.site y) (hs : D.slot x = D.slot y) : x = y := by
  rcases x with ⟨c, b⟩|p <;> rcases y with ⟨d, a⟩|q
  · obtain ⟨rfl, he⟩ := Prod.mk.inj (Option.some.inj (code.injective hs))
    have hc := D.linked_at c
    have hd := D.linked_at d
    have eq : c = d := by
      apply Subtype.ext
      cases b
      · exact Prod.ext hv (D.number_inj hc hd hv he)
      · exact Prod.ext (D.number_inj (D.sym _ _ hc) (D.sym _ _ hd) hv he) hv
    rw [eq]
  · cases code.injective hs
  · cases code.injective hs
  · exact congrArg Sum.inr (D.name.injective hv)

def line (v : (G).V) (s : B 4) : Option D.Line :=
  if h : ∃ p, D.site p = v ∧ D.slot p = s then some h.choose else none

theorem line_eq (v : (G).V) (s : B 4) (p : D.Line) :
    D.line v s = some p ↔ D.site p = v ∧ D.slot p = s := by
  unfold line
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun he =>
      D.slot_inj (h.choose_spec.1.trans he.1.symm) (h.choose_spec.2.trans he.2.symm)⟩
  · rename_i h
    exact iff_of_false (by simp) (fun e => h ⟨p, e⟩)

def sizeAt (v : (G).V) (s : B 4) := (D.line v s).elim 0 D.width

theorem sizeAt_slot (v : (G).V) (l : D.Line) (h : D.site l = v) :
    D.sizeAt v (D.slot l) = D.width l := by
  rw [sizeAt, (D.line_eq ..).mpr ⟨h, rfl⟩]; rfl

def localBit (v : (G).V) (p : (G).Port v) := D.codec ((G).portEquiv ⟨v, p⟩)

theorem local_site (v : (G).V) (p : (G).Port v) : D.site (D.localBit v p).1 = v := by
  rw [localBit, site_codec, Diagram.station_port]

def address (v : (G).V) (p : (G).Port v) : Σ s, Fin (D.sizeAt v s) :=
  ⟨D.slot (D.localBit v p).1, (D.localBit v p).2.cast (D.sizeAt_slot _ _ (D.local_site v p)).symm⟩

theorem bijective (v : (G).V) : Function.Bijective (D.address v) := by
  constructor
  · intro a b he
    have h := D.slot_inj ((D.local_site _ a).trans (D.local_site _ b).symm) (congrArg Sigma.fst he)
    have e : D.localBit v a = D.localBit v b := Sigma.ext h
      ((Fin.heq_ext_iff (congrArg D.width h)).mpr (congrArg (fun i => i.2.val) he))
    exact eq_of_heq (Sigma.mk.inj ((G).portEquiv.injective (D.codec.injective e))).2
  · rintro ⟨s, i⟩
    cases h : D.line v s with
    | none => have := i.isLt; simp [sizeAt, h] at this
    | some l =>
      obtain ⟨hv, hs⟩ := (D.line_eq ..).mp h
      have hw : D.sizeAt v s = D.width l := by rw [sizeAt, h]; rfl
      obtain ⟨⟨u, p⟩, he⟩ := ((G).portEquiv.trans D.codec).surjective ⟨l, i.cast hw⟩
      change D.localBit u p = _ at he
      have hu : u = v := (D.local_site u p).symm.trans (he ▸ hv)
      subst u
      refine ⟨p, ?_⟩
      have h₁ : (D.address v p).1 = s := (congrArg (fun k : D.Bit => D.slot k.1) he).trans hs
      exact Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg (D.sizeAt v) h₁)).mpr
        (congrArg (fun k : D.Bit => k.2.val) he))

abbrev Guide := B 4 → Option (B 3 × B 0 × B 4)

/-- Only the guide depends on the placement of the device. Its alphabet
is fixed independently of the original graph and the stack width. -/
def pattern (v : (G).V) (g : Guide) : Pattern F 3 0 4 where
  width _ := D.sizeAt v
  direction _ s := (D.line v s).elim false D.side
  peer _ := g
  value _ x := sample ((G).table v) (fun p => x (D.address v p).1 (D.address v p).2)

end Unification.OmegaNetworks.Compression.Rounds.Stack.Device
end

/-! # One shared dictionary for the devices of a stack -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Stack
open Assembly Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {t : ℕ}

def emptyPattern (F : Type) [Field F] : Pattern F 3 0 4 where
  width _ _ := 0
  direction _ _ := false
  peer _ _ := none
  value _ _ := 1

structure Codec (G : Diagram F a b) (f : ∀ v, Device (G.table v) t) (ℓ : ℕ) where
  decode : B ℓ → Pattern F 3 0 4
  label : ∀ v, (f v).diagram.V → Device.Guide → B ℓ
  read : ∀ v z a, decode (label v z a) = (f v).pattern z a
  blank : B ℓ
  empty : decode blank = emptyPattern F

/-- Equal tables use the same device. A label names only a table, a
vertex within that device and a guide. Reserve one extra blank label. -/
theorem codec (G : Diagram F a b) (ht : 0 < t) (bound : ∀ v, G.arity v ≤ 2 ^ t)
    {M : ℕ} (hc : (univ.image G.table).card ≤ M) :
    ∃ f : ∀ v, Device (G.table v) t,
      Nonempty (Codec G f (Nat.clog 2 (1 + M * 4 * (1 + 2 ^ t) * (t + 1) * Nat.card Device.Guide))) := by
  let L := univ.image G.table
  have hwidth (T : L) : wd T.val.1 + wd T.val.2.1 ≤ 2 ^ t := by
    obtain ⟨v, _, hv⟩ := mem_image.mp T.property
    rw [← hv]
    exact bound v
  let D (T : L) := Classical.choice (device T.val t ht (hwidth T))
  let ofV (v : G.V) : L := ⟨G.table v, mem_image_of_mem _ (mem_univ v)⟩
  let f := fun v => D (ofV v)
  let K := Option (Σ T : L, (D T).diagram.V × Device.Guide)
  let N := 1 + M * 4 * (1 + 2 ^ t) * (t + 1) * Nat.card Device.Guide
  have hcard : Fintype.card K ≤ N := by
    have hs (T : L) : Fintype.card (D T).diagram.V ≤ 4 * (1 + 2 ^ t) * (t + 1) := by
      refine (D T).size.trans ?_
      have := hwidth T
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    simp only [K, Fintype.card_option, Fintype.card_sigma, Fintype.card_prod, ←Nat.card_eq_fintype_card (α := Device.Guide)]
    calc
      _ ≤ (∑ _ : L, 4 * (1 + 2 ^ t) * (t + 1) * Nat.card Device.Guide) + 1 :=
        Nat.add_le_add_right (sum_le_sum fun T _ => Nat.mul_le_mul_right _ (hs T)) _
      _ ≤ N := by
        rw [sum_const, card_univ, Fintype.card_coe, Nat.nsmul_eq_mul]
        unfold N
        conv_rhs => rw [add_comm]
        simp only [mul_assoc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := K) (β := B (Nat.clog 2 N))
    (by rw [Fintype.card_fin]; exact hcard.trans (Nat.le_pow_clog (by decide) _))
  let pattern : K → Pattern F 3 0 4
    | none => emptyPattern F
    | some z => (D z.1).pattern z.2.1 z.2.2
  let decode := pattern ∘ Function.invFun e
  have read (k : K) : decode (e k) = pattern k :=
    congrArg pattern (Function.leftInverse_invFun e.injective k)
  exact ⟨f, ⟨⟨decode, fun v z g => e (some ⟨ofV v, z, g⟩),
    fun v z g => read (some ⟨ofV v, z, g⟩), e none, read none⟩⟩⟩

end Unification.OmegaNetworks.Compression.Rounds.Stack
end

/-! # Tracking all named ports through a stack of local devices -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Stack.Label
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h t n : ℕ} (G : Diagram F a b)
  (f : ∀ v, Device (G.table v) t) (c : Cell h × Fin (2 ^ t) ≃ Fin n)

def wireEnd (e : G.E) (b : Bool) : G.End := cond b (.inr (.inr e)) (.inl (.inr e))

abbrev Stub := Σ v, (f v).Line

def site (s : Stub G f) : Location G f := ⟨s.1, (f s.1).site s.2⟩
def slot (s : Stub G f) := (f s.1).slot s.2
def side (s : Stub G f) := (f s.1).side s.2
def width (s : Stub G f) := (f s.1).width s.2

def outer (e : G.End) : Stub G f :=
  let q := G.portEquiv.symm e
  ⟨q.1, .inr q.2⟩

def inner (v : G.V) (e : (f v).diagram.E) (s : Bool) : Stub G f :=
  ⟨v, .inl ((f v).link e, s)⟩

def lift := (BatchDescent.Stack.gathered G c).plugEnd (fun v => (f v.2).diagram)

def read (e : (built G f c).End) : Cell h × Stub G f × ℕ :=
  let i := (lift G f c).symm e
  let b := (f i.1.2).codec i.2
  (i.1.1, ⟨i.1.2, b.1⟩, b.2.val)

end Unification.OmegaNetworks.Compression.Rounds.Stack.Label
end

/-! # Matching local spans without using full vertex names in the labels -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Stack.Label
open Assembly Finset
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {t : ℕ} (G : Diagram F a b)
  (f : ∀ v, Device (G.table v) t)

private def across : G.End → Option (Stub G f)
  | .inl (.inr e) => some (outer G f (.inr (.inr e)))
  | .inr (.inr e) => some (outer G f (.inl (.inr e)))
  | _ => none

def mate : Stub G f → Option (Stub G f)
  | ⟨v, .inl (e, b)⟩ => some ⟨v, .inl (e, !b)⟩
  | ⟨v, .inr p⟩ => across G f (G.portEquiv ⟨v, p⟩)

private theorem mate_outer (e : G.End) : mate G f (outer G f e) = across G f e :=
  congrArg (across G f) (G.portEquiv.apply_symm_apply e)

theorem mate_edge (e : G.E) (b : Bool) :
    mate G f (outer G f (wireEnd G e b)) = some (outer G f (wireEnd G e (!b))) := by
  rw [mate_outer]; cases b <;> rfl

theorem mate_inner (v : G.V) (e : (f v).diagram.E) (b : Bool) :
    mate G f (inner G f v e b) = some (inner G f v e (!b)) := rfl

theorem mate_boundary (i : slots a ⊕ slots b) :
    mate G f (outer G f (boundaryEnd G i)) = none := by
  rw [mate_outer]; cases i <;> rfl

theorem side_outer (e : G.End) : side G f (outer G f e) = e.isRight := by
  cases e <;> rfl

private theorem adjacent_outer (e : G.End) :
    site G f (outer G f (other G e)) ∈ Device.neighbors G f (site G f (outer G f e)) :=
  mem_insert.mpr (.inl (Device.partner_end G f e).symm)

theorem mate_props {i j : Stub G f} (h : mate G f i = some j) :
    mate G f j = some i ∧ width G f i = width G f j ∧ side G f i ≠ side G f j ∧
    site G f j ∈ Device.neighbors G f (site G f i) := by
  rcases i with ⟨v, ⟨e, z⟩|p⟩
  · have : j = ⟨v, .inl (e, !z)⟩ := (Option.some.inj h).symm
    subst j
    have w := (f v).linked_at e
    cases z
    · exact ⟨rfl, rfl, Bool.false_ne_true, mem_insert_of_mem (mem_image_of_mem (Sigma.mk v) w)⟩
    · exact ⟨rfl, rfl, Ne.symm Bool.false_ne_true,
        mem_insert_of_mem (mem_image_of_mem (Sigma.mk v) ((f v).sym _ _ w))⟩
  · have e : (⟨v, .inr p⟩ : Stub G f) = outer G f (G.portEquiv ⟨v, p⟩) :=
      congrArg (fun k : Σ v, G.Port v => (⟨k.1, .inr k.2⟩ : Stub G f))
        (G.portEquiv.symm_apply_apply ⟨v, p⟩).symm
    rw [e] at h ⊢
    rw [mate_outer] at h
    generalize G.portEquiv ⟨v, p⟩ = k at h ⊢
    rcases k with (i|d)|(i|d)
    · cases h
    · obtain rfl := Option.some.inj h
      exact ⟨mate_edge G f d true, rfl, Bool.false_ne_true, adjacent_outer G f (.inl (.inr d))⟩
    · cases h
    · obtain rfl := Option.some.inj h
      exact ⟨mate_edge G f d false, rfl, Ne.symm Bool.false_ne_true, adjacent_outer G f (.inr (.inr d))⟩

end Unification.OmegaNetworks.Compression.Rounds.Stack.Label
end

/-! # The block, span and ordinal of every end of the joined stack -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Stack.Label
open Assembly Packing

variable {F : Type} [Field F] {a b : Wire} {h t n : ℕ} (G : Diagram F a b)
  (f : ∀ v, Device (G.table v) t) (c : Cell h × Fin (2 ^ t) ≃ Fin n)

private theorem read_outer (z : Cell h × Fin (2 ^ t)) (i : G.End) (e : (built G f c).End)
    (he : let p := G.portEquiv.symm i
      (lift G f c).symm e = ⟨(z.1, p.1), boundaryEnd (f p.1).diagram
        ((BatchDescent.Stack.pin (G.table p.1) (2 ^ t)).symm (z.2, p.2))⟩) :
    read G f c e = (z.1, outer G f i, z.2.val) := by
  unfold read
  rw [he]
  let p := G.portEquiv.symm i
  let D := f p.1
  let q := (BatchDescent.Stack.pin (G.table p.1) (2 ^ t)).symm (z.2, p.2)
  have hc : D.codec (boundaryEnd D.diagram q) = ⟨.inr p.2, z.2⟩ := by
    change D.encode _ = _
    rw [D.encode_boundary, Device.externalPin]
    exact congrArg (fun r => (⟨.inr r.2, r.1⟩ : D.Bit))
      ((BatchDescent.Stack.pin (G.table p.1) (2 ^ t)).apply_symm_apply (z.2, p.2))
  exact congrArg (fun r : D.Bit => (z.1, (⟨p.1, r.1⟩ : Stub G f), r.2.val)) hc

theorem read_edge (z : Cell h × Fin (2 ^ t)) (e : G.E) (s : Bool) :
    read G f c (wireEnd (built G f c) (.inl (z, e)) s) = (z.1, outer G f (wireEnd G e s), z.2.val) := by
  apply read_outer
  cases s <;> rfl

theorem read_inner (z : Cell h) (v : G.V) (e : (f v).diagram.E) (s : Bool) :
    read G f c (wireEnd (built G f c) (.inr ⟨(z, v), e⟩) s) =
      (z, inner G f v e s, ((f v).bundle e).2.val) := by
  cases s <;> rfl

def copiedPort (a b : Wire) (n : ℕ) :
    slots (copies a n) ⊕ slots (copies b n) ≃ Fin n × (slots a ⊕ slots b) :=
  ((Diagonal.port a n).sumCongr (Diagonal.port b n)).trans (Equiv.prodSumDistrib _ _ _).symm

theorem read_boundary (i : slots (copies a n) ⊕ slots (copies b n)) :
    let p := copiedPort a b n i
    let z := c.symm p.1
    read G f c (boundaryEnd (built G f c) i) = (z.1, outer G f (boundaryEnd G p.2), z.2.val) := by
  apply read_outer
  cases i <;> rfl

end Unification.OmegaNetworks.Compression.Rounds.Stack.Label
end

section
/-! # Locality of dyadic marks -/

namespace Unification.OmegaNetworks.Compression.Assembly.Group
open Packing

variable {V U : Type} (E : V → Finset V) (d : V → V → ℕ)

/-- The index records the accumulated change of depth. -/
inductive Walk (v : V) : ℕ → V → Prop
  | root : Walk v 0 v
  | edge {i a b} : Walk v i a → b ∈ E a → Walk v (i + 2 * d a b) b

variable (A : U → Finset U) (c : U → U → ℕ) (p : U → V) (v : U) (h : ℕ)

/-- Slots may repeat a host. Edges that can only act above the height
budget need not be stored. -/
structure Window : Prop where
  edge : ∀ i j, j ∈ A i → p j ∈ E (p i) ∧ c i j = d (p i) (p j)
  full : ∀ i j k, Walk E d (p v) k (p i) → j ∈ E (p i) → k + 2 * d (p i) j < h →
    ∃ t ∈ A i, p t = j

variable {E d A c p v h} {M : V → (i : ℕ) → Cell i → Prop}

private theorem shift {x y : V} {i k : ℕ} (he : y ∈ E x) (hk : k = d x y)
    (j : Cell (i + 2 * k)) (hj : Spread E d M y _ j) :
    Spread E d M x i (ancestor (by omega) j) := by
  subst k
  exact .move he j hj

variable (w : Window E d A c p v h)
include w

private theorem push {u i z} (m : Spread A c (fun a => M (p a)) u i z) :
    Spread E d M (p u) i z := by
  induction m with
  | start m => exact .start m
  | @move x y i e z _ ih =>
    obtain ⟨he, hd⟩ := w.edge _ _ e
    exact shift he hd z ih

private theorem pull (hb : ∀ t i z, M t i z → i < h) {x i z} (m : Spread E d M x i z) :
    ∀ {a k}, p a = x → Walk E d (p v) k x → k ≤ i → Spread A c (fun a => M (p a)) a i z := by
  induction m with
  | start m => rintro a k rfl _ _; exact .start m
  | @move x y i e z hm ih =>
    rintro a k rfl hpath hk
    obtain ⟨b, he, hy⟩ := w.full a y k hpath e (lt_of_le_of_lt (Nat.add_le_add_right hk _) (hm.depth hb))
    have hs := ih hy (hpath.edge e) (Nat.add_le_add_right hk _)
    have hd : d (p a) y = c a b := by rw [← hy, (w.edge a b he).2]
    exact shift he hd z hs

theorem Window.spread (hb : ∀ t i z, M t i z → i < h) :
    Spread A c (fun a => M (p a)) v = Spread E d M (p v) := by
  funext i z
  exact propext ⟨push w, fun m => pull w hb m rfl .root (Nat.zero_le _)⟩

end Unification.OmegaNetworks.Compression.Assembly.Group
end

section
/-! # Bounded records for local grouping decisions -/

namespace Unification.OmegaNetworks.Compression.Assembly.Group
open Coloring

/-- Live bit, the two neighbor masks, then loads of all group members
at the visible hosts. Position zero is the center. -/
abbrev Patch (q h b : ℕ) := Format.pair .bit (.pair
  (.vec q (.vec q (.pair .bit .bit))) (.vec q (.vec h (.addr b))))

abbrev Labels (h : ℕ) := Format.vec h (.addr (h + 1))

/-- Split counts and all candidate labelings. -/
abbrev Summary (h : ℕ) := Format.pair (.vec h (.addr h)) (.vec h (Labels h))

theorem width_patch (q h b : ℕ) : (Patch q h b).width = 1 + 2 ^ q * (2 ^ q * 2 + 2 ^ h * b) := by
  simp [Patch, mul_add]

theorem width_summary (h : ℕ) : (Summary h).width = 2 ^ h * (h + 2 ^ h * (h + 1)) := by
  simp only [Summary, Labels, Format.width_pair, Format.width_vec, Format.width_addr, mul_add]
  rw [Format.width_addr (h + 1), mul_add, mul_add]

end Unification.OmegaNetworks.Compression.Assembly.Group
end

/-!
# Electing the common mixer and recovering dyadic leaf labels

Only local load and incidence records index the table of candidates.
The common mixer is elected by summing the split counts over live hosts.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Group
open Coloring Finset Packing
open scoped Classical

variable {V : Type} {q h b m : ℕ}

def graph (x : (Patch q h b).obj) (i : B q) : Finset (B q) :=
  univ.filter fun j => (x.2.1 i j).1

def core (x : (Patch q h b).obj) (i : B q) : Finset (B q) :=
  univ.filter fun j => (x.2.1 i j).2

def load (f : B b → ℝ) (x : (Patch q h b).obj) (i : B q) (u : Cell h) :=
  f (x.2.2 i (cellIndex h u))

def atLeaf (M : (i : ℕ) → Cell i → Prop) (x : Cell h) : B (h + 1) :=
  intervalCode h ⟨⟨leafDepth M x, Nat.lt_succ_of_le (leafDepth_le M x)⟩,
    ancestor (leafDepth_le M x) x⟩

def summarize (Δ D : ℕ) (f : B b → ℝ) (x : (Patch q h b).obj) : (Summary h).obj :=
  let E := graph x
  let d := delay (core x) Δ D
  let l := load f x
  (fun t => if x.1 then ⟨splits E d l t 0, splits_le E d l t 0⟩ else 0,
   fun t i => atLeaf (marks E d l t 0) (menu h t ((cellIndex h).symm i)))

def winner (x : B m → (Summary h).obj) : B h :=
  elect ⊥ (fun t i => (x i).1 t)

def decideAll (Δ D : ℕ) (f : B b → ℝ) (x : B m → (Patch q h b).obj) :
    B m → (Labels h).obj :=
  let y := summarize Δ D f ∘ x
  fun i => (y i).2 (winner y)

variable (E : V → Finset V) (d : V → V → ℕ) (l : V → Cell h → ℝ)
  (Δ D : ℕ) (f : B b → ℝ) (x : B m → (Patch q h b).obj) (host : V ↪ B m)

structure Represents : Prop where
  live : ∀ i, (x i).1 = true ↔ i ∈ Set.range host
  patch : ∀ v, ∃ p : B q → V, p 0 = v ∧
    Window E d (graph (x (host v))) (delay (core (x (host v))) Δ D) p 0 h ∧
    load f (x (host v)) = l ∘ p

variable {E d l Δ D f x host}
  (H : Represents E d l Δ D f x host) (hb : ∀ v u, l v u ≤ 1)
include H hb

theorem Represents.marks (v : V) (t : B h) :
    Packing.marks (graph (x (host v))) (delay (core (x (host v))) Δ D)
      (load f (x (host v))) t 0 = Packing.marks E d l t v := by
  obtain ⟨p, hp, w, he⟩ := H.patch v
  rw [he]
  let M i := heavy (l i) (menu h t).toEquiv
  have ht := w.spread (M := M) (fun v _ _ z => heavy.lt (hb v) z)
  rw [hp] at ht
  exact ht

theorem Represents.best [Fintype V] : best E d l (winner (summarize Δ D f ∘ x)) := by
  let y := summarize Δ D f ∘ x
  have eq (t : B h) : ∑ i, ((y i).1 t).val = ∑ v, splits E d l t v := by
    rw [← sum_subset (subset_univ (univ.map host))]
    · rw [sum_map]
      apply sum_congr rfl
      intro v _
      have he := (H.live (host v)).mpr ⟨v, rfl⟩
      simp only [y, Function.comp_apply, summarize, he, ↓reduceIte, splits, H.marks hb]
    · intro i _ hi
      have he : (x i).1 ≠ true := fun e => by
        obtain ⟨v, rfl⟩ := (H.live _).mp e
        exact hi (mem_map.mpr ⟨v, mem_univ _, rfl⟩)
      simp [y, summarize, he]
  intro t
  rw [← eq, ← eq]
  exact elect_min (fun t i => (y i).1 t) t

theorem Represents.label (v : V) (u : Cell h) :
    let pick := winner (summarize Δ D f ∘ x)
    decideAll Δ D f x (host v) (cellIndex h u) =
      atLeaf (Packing.marks E d l pick v) (menu h pick u) := by
  simp only [decideAll, Function.comp_apply, summarize, Equiv.symm_apply_apply, H.marks hb]

end Unification.OmegaNetworks.Compression.Assembly.Group
end

/-!
# Uniform grouping network

There are two table labels. Their arities are independent of the number
of hosts and the number of groups. The only long-range operation is
the election on columns of short split counts.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Group
open Coloring
open scoped Classical

def electionCost (m h : ℕ) :=
  2 ^ h * (2 ^ m * (100 + h) ^ 5 + (100 + (h + (h + m))) ^ 42)

abbrev Query (h : ℕ) := Format.pair (.addr h) (Summary h)

def result (h : ℕ) (x : (Query h).obj) : (Labels h).obj := x.2.2 x.1

variable (F : Type) [Field F]

private theorem query_net (m h : ℕ) :
    Circuit F (.vec m (Summary h)) (.vec m (Query h)) (fun x i => (winner x, x i))
      (16 * (2 ^ m * (h + (Summary h).width)) + electionCost m h) := by
  let R := Format.vec m (Summary h)
  let D := Format.vec h (.vec m (.addr h))
  have pr : Circuit F R D (fun x t i => (x i).1 t) (R.width + 2 * D.width) := by
    apply Circuit.project (A := R) (D := D) (fun i => (i.2.1, .inl (i.1, i.2.2)))
    exact fun _ _ => rfl
  have hd : D.width ≤ R.width := by
    simp only [R, D, Format.width_vec, Format.width_addr]
    rw [width_summary h, mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  let A := Format.pair (.addr h) R
  let B := Format.vec m (Query h)
  have post : Circuit F A B (fun y i => (y.1, y.2 i)) (A.width + 2 * B.width) := by
    apply Circuit.project (A := A) (D := B) (fun i => Sum.elim Sum.inl (fun t => Sum.inr (i.1, t)) i.2)
    rintro x ⟨i, t | t⟩ <;> rfl
  have hn := ((pr.comp (election F m h h ⊥)).pair (Circuit.id F R)).comp post
  refine hn.mono ?_
  change 5 * R.width + (R.width + 2 * D.width + electionCost m h) + R.width +
    (A.width + 2 * B.width) ≤ _
  have hpos : h ≤ 2 ^ m * h := Nat.le_mul_of_pos_left _ (by positivity)
  rw [show A.width = h + R.width by simp [A],
    show B.width = 2 ^ m * (h + (Summary h).width) by simp only [B, Query, Format.width_vec,
      Format.width_pair, Format.width_addr]]
  rw [show R.width = 2 ^ m * (Summary h).width from Format.width_vec _ _] at hd ⊢
  rw [mul_add]
  omega

def keys (q h b Δ D : ℕ) (f : B b → ℝ) : Finset (Table F) :=
  {lookup F (Patch q h b) (Summary h) (fun x y => @ite F (summarize Δ D f x = y) (Classical.propDecidable _) 1 0),
   lookup F (Query h) (Labels h) (fun x y => @ite F (result h x = y) (Classical.propDecidable _) 1 0)}

def arity (q h b : ℕ) := (Patch q h b).width + (Summary h).width + h + (Labels h).width

def cost (m q h b : ℕ) := 100 * (2 ^ m * (1 + arity q h b)) + 4 * electionCost m h

variable {q h b Δ D : ℕ} {f : B b → ℝ}

theorem card_keys : (keys F q h b Δ D f).card ≤ 2 := Finset.card_le_two

theorem arity_keys {T : Table F} (ht : T ∈ keys F q h b Δ D f) :
    Processor.arity T ≤ arity q h b := by
  simp only [keys, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    simp only [Processor.arity, lookup, wd_word, arity, Query, Format.width_pair,
      Format.width_addr] <;> omega

theorem compute {u : ℕ} {L : Set (Table F)} (m : ℕ) (hu : 3 ≤ u)
    (hb : arity q h b ≤ u) (hL : (keys F q h b Δ D f : Set _) ⊆ L) :
    Map F u L (.vec m (Patch q h b)) (.vec m (Labels h)) (decideAll Δ D f) (cost m q h b) := by
  have ht : Map F u L (Patch q h b) (Summary h) (summarize Δ D f) (1 + arity q h b) := by
    apply Kernel.mono (Kernel.lookup (by unfold arity at hb; omega) (hL (by simp [keys])))
    unfold arity
    omega
  have hr : Map F u L (Query h) (Labels h) (result h) (1 + arity q h b) := by
    have he : (Query h).width = h + (Summary h).width := by simp only [Query,
      Format.width_pair, Format.width_addr]
    apply Kernel.mono (Kernel.lookup (by unfold arity at hb; omega) (hL (by simp [keys])))
    unfold arity
    omega
  have first := Map.vec (t := m) _ (fun _ => ht)
  have last := Map.vec (t := m) _ (fun _ => hr)
  refine ((first.comp (Map.circuit hu (query_net F m h))).comp last).mono ?_
  unfold cost
  have ha := Nat.mul_le_mul_left (2 ^ m) (show h + (Summary h).width ≤ 1 + arity q h b by
    unfold arity; omega)
  omega

end Unification.OmegaNetworks.Compression.Assembly.Group
end

/-! # The computed labels certify a balanced partition -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Group

open Coloring Packing

variable {V : Type} [Fintype V] {q h b m k Δ D : ℕ} {E C : V → Finset V}
  {l : V → Cell h → ℝ} {B' : ℝ} {f : B b → ℝ} {x : B m → (Patch q h b).obj} {host : V ↪ B m}

theorem Represents.grouping
    (H : Represents E (delay C Δ D) (relative k B' l) Δ D f x host)
    (hΔ : 0 < Δ) (hD : 0 < D) (hk : 1 ≤ k) (hkh : k ≤ h) (hB : 0 < B')
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ E v) (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hl : ∀ v i, 0 ≤ l v i ∧ l v i ≤ B') :
    ∃ g : Grouping E C Δ D k B' l, ∀ v i,
      decideAll Δ D f x (host v) (cellIndex h i) = intervalCode h (g.here v i).2 := by
  have hb (v : V) (i : Cell h) : relative k B' l v i ≤ 1 := by
    apply (div_le_one (mul_pos (by positivity) hB)).mpr
    exact (hl v i).2.trans (le_mul_of_one_le_left hB.le (one_le_pow₀ (by norm_num)))
  let pick := winner (summarize Δ D f ∘ x)
  let g := groupBy E C Δ D hΔ hD eSym cSym sub eDeg cDeg hk hkh B' hB l hl pick (H.best hb)
  exact ⟨g, fun v i => H.label hb v i⟩

end Unification.OmegaNetworks.Compression.Assembly.Group
end

/-!
# Names and neighbors of child hosts

An address consists of a parent host and a dyadic interval. Only
intersecting intervals at nearby depths need neighbor slots. Their
enumeration is fixed by the height and degree, independently of the
parent graph. A third neighborhood gives the post-contraction graph.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Child
open Packing Coloring
open scoped Classical
variable {V : Type} {m h D d : ℕ}

abbrev Interval (h : ℕ) := Σ i : Fin (h + 1), Cell i.val

def host (p : V ↪ B m) (h : ℕ) : Site V h ↪ B (m + (h + 1)) :=
  (p.prodMap (intervalCode h)).trans (Match.rowIndex m (h + 1)).symm.toEmbedding

@[simp] theorem host_parts (p : V ↪ B m) (v : Site V h) :
    Match.rowIndex m (h + 1) (host p h v) = (p v.1, intervalCode h v.2) :=
  (Match.rowIndex m (h + 1)).apply_symm_apply _

def close (D : ℕ) (x : Interval h) : Finset (Site Unit h) :=
  near (fun _ => {()}) D ((), x)

private theorem interval_contains (x : Interval h) : ∃ i, Site.contains ((), x) i := by
  let f (i : Fin h) := if e : i.val < x.1 then x.2 ⟨i.val, e⟩ else 0
  refine ⟨f, funext fun i => ?_⟩
  simp [ancestor, f, show i.val < x.1.val from i.isLt]
  rfl

theorem near_iff [Fintype V] (N : V → Finset V) (D : ℕ) (x y : Site V h) :
    y ∈ near N D x ↔ y = x ∨ y.1 ∈ N x.1 ∧ ((), y.2) ∈ close D x.2 := by
  rw [mem_near, close, mem_near]
  constructor
  · rintro (rfl | ⟨ha, hb, hc, hd⟩)
    · exact .inl rfl
    · exact .inr ⟨ha, .inr ⟨by simp, hb, hc, hd⟩⟩
  · rintro (rfl | ⟨ha, he | ⟨_, hb, hc, hd⟩⟩)
    · exact .inl rfl
    · have hj : y.2 = x.2 := congrArg (fun p : Site Unit h => p.2) he
      rcases x with ⟨v, j⟩
      rcases y with ⟨w, k⟩
      change k = j at hj
      subst k
      obtain ⟨i, hi⟩ := interval_contains j
      exact .inr ⟨ha, ⟨i, hi, hi⟩, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · exact .inr ⟨ha, hb, hc, hd⟩

def width (h D : ℕ) := min (h + 1) (Nat.clog 2 ((4 * D) ^ 300))

private theorem close_card (hD : 0 < D) (x : Interval h) :
    (close D x).card ≤ 2 ^ width h D := by
  unfold width
  rcases min_choice (h + 1) (Nat.clog 2 ((4 * D) ^ 300)) with e | e <;> rw [e]
  · refine (Finset.card_le_univ _).trans ?_
    simpa [pow_succ'] using Site.card Unit h
  · exact (near_card _ _ hD (by simp; omega) _).trans (Nat.le_pow_clog (by decide) _)

def seat (h D : ℕ) (x : B (h + 1)) (j : B (width h D)) : Option (B (h + 1)) :=
  if hx : x ∈ Set.range (intervalCode h) then
    let S := close D hx.choose
    if hj : j.val < S.card then some (intervalCode h (S.equivFin.symm ⟨j.val, hj⟩).val.2)
    else none
  else none

private theorem seat_at (x : Interval h) (j : B (width h D)) :
    seat h D (intervalCode h x) j =
      if e : j.val < (close D x).card then
        some (intervalCode h ((close D x).equivFin.symm ⟨j.val, e⟩).val.2) else none := by
  have hx : intervalCode h x ∈ Set.range (intervalCode h) := ⟨x, rfl⟩
  have eq := (intervalCode h).injective hx.choose_spec
  rw [seat, dite_eq_left hx, eq]

theorem hits (hD : 0 < D) (x : Interval h) (y : B (h + 1)) :
    (∃ j, seat h D (intervalCode h x) j = some y) ↔
      ∃ w : Interval h, ((), w) ∈ close D x ∧ intervalCode h w = y := by
  let S := close D x
  constructor
  · rintro ⟨j, hj⟩
    rw [seat_at] at hj
    split at hj
    next h =>
      let p := S.equivFin.symm ⟨j.val, h⟩
      exact ⟨p.val.2, p.property, Option.some.inj hj⟩
    next => contradiction
  · rintro ⟨w, hw, rfl⟩
    let j := S.equivFin ⟨((), w), hw⟩
    refine ⟨Fin.castLE (close_card hD x) j, ?_⟩
    rw [seat_at, dite_eq_left (show (Fin.castLE (close_card hD x) j).val < (close D x).card from j.isLt)]
    change some (intervalCode h (S.equivFin.symm j).val.2) = _
    rw [show S.equivFin.symm j = _ from S.equivFin.symm_apply_apply _]

abbrev Input (m d : ℕ) := Format.vec m (.vec d (.pair .bit (.addr m)))
abbrev nextWidth (h D d : ℕ) := (d + width h D + 1) * 3

def step (h D : ℕ) (x : (Input m d).obj) (i : B (m + (h + 1))) (j : B (d + width h D)) :=
  let p := Match.rowIndex m (h + 1) i
  let q := Match.rowIndex d (width h D) j
  let r := x p.1 q.1
  if r.1 then (seat h D p.2 q.2).elim i (fun z => (Match.rowIndex m (h + 1)).symm (r.2, z)) else i

def neighbors (h D : ℕ) (x : (Input m d).obj) : (Neighborhood.Rows (m + (h + 1)) (nextWidth h D d)).obj :=
  Neighborhood.expand 3 (step h D x)

end Unification.OmegaNetworks.Compression.Assembly.Child
end

/-! # Exact support of the child host dictionary -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Child
open Packing Coloring Neighborhood
open scoped Classical
variable {V : Type} {m d h D : ℕ} {N : V → Finset V} {p : V ↪ B m} {X : (Input m d).obj}

structure Presents (N : V → Finset V) (p : V ↪ B m) (X : (Input m d).obj) : Prop where
  live : ∀ v u, (∃ i, X (p v) i = (true, u)) ↔ ∃ w ∈ N v, p w = u
  idle : ∀ v ∉ Set.range p, ∀ i, (X v i).1 = false

theorem Presents.step_idle (H : Presents N p X) {x : B (m + (h + 1))}
    (hx : x ∉ Set.range (host p h)) (i : B (d + width h D)) : step h D X x i = x := by
  let y := Match.rowIndex m (h + 1) x
  by_cases hp : y.1 ∈ Set.range p
  · obtain ⟨v, hv⟩ := hp
    have hi : y.2 ∉ Set.range (intervalCode h) := by
      rintro ⟨k, hk⟩
      refine hx ⟨(v, k), (Match.rowIndex m (h + 1)).injective ?_⟩
      rw [host_parts]
      exact Prod.ext hv hk
    have hs (j) : seat h D y.2 j = none := dite_eq_right hi
    unfold step
    simp only [show (Match.rowIndex m (h + 1)) x = y from rfl, hs, Option.elim_none, ite_self]
  · unfold step
    simp only [show (Match.rowIndex m (h + 1)) x = y from rfl, H.idle _ hp, Bool.false_eq_true,
      ↓reduceIte]

theorem Presents.idle_neighbors (H : Presents N p X) {x : B (m + (h + 1))}
    (hx : x ∉ Set.range (host p h)) (i : B (nextWidth h D d)) : neighbors h D X x i = x := by
  have go {k y} (hy : Reach (step h D X) k x y) : y = x := by
    induction k with
    | zero => exact Eq.symm hy
    | succ k ih =>
      obtain ⟨z, hz, he⟩ := hy
      have eq : z = x := hz.elim id (fun ⟨j, hj⟩ => hj.symm.trans (H.step_idle hx j))
      exact ih (eq ▸ he)
  exact go (k := 3) (Neighborhood.mem.mp ⟨i, rfl⟩)

variable [Fintype V] (H : Presents N p X) (hD : 0 < D)
include H hD

theorem Presents.step_mem (v : Site V h) (y : B (m + (h + 1))) :
    (y = host p h v ∨ ∃ i, step h D X (host p h v) i = y) ↔
      ∃ u ∈ near N D v, host p h u = y := by
  have idle : ∃ u ∈ near N D v, host p h u = host p h v := ⟨v, near_self .., rfl⟩
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact idle
    let t := Match.rowIndex d (width h D) i
    simp only [step, host_parts]
    change ∃ u ∈ _, host p h u = if (X (p v.1) t.1).1 then
      (seat h D (intervalCode h v.2) t.2).elim _ _ else _
    cases he : X (p v.1) t.1 with
    | mk b z =>
      cases b
      · exact idle
      cases hz : seat h D (intervalCode h v.2) t.2 with
      | none => exact idle
      | some w =>
        obtain ⟨a, ha, rfl⟩ := (H.live v.1 z).mp ⟨t.1, he⟩
        obtain ⟨b, hb, rfl⟩ := (hits hD v.2 w).mp ⟨t.2, hz⟩
        exact ⟨(a, b), (near_iff _ _ _ _).mpr (.inr ⟨ha, hb⟩), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rcases (near_iff _ _ _ _).mp hu with rfl | ⟨ha, hb⟩
    · exact .inl rfl
    obtain ⟨i, hi⟩ := (H.live _ _).mpr ⟨_, ha, rfl⟩
    obtain ⟨j, hj⟩ := (hits hD _ _).mpr ⟨_, hb, rfl⟩
    refine .inr ⟨(Match.rowIndex d (width h D)).symm (i, j), ?_⟩
    simp only [step, host_parts, Equiv.apply_symm_apply, hi, hj, ↓reduceIte, Option.elim_some]
    rfl

theorem Presents.mem (v : Site V h) (y : B (m + (h + 1))) :
    (∃ i, neighbors h D X (host p h v) i = y) ↔ ∃ u ∈ cube (near N D) v, host p h u = y := by
  unfold neighbors
  rw [Neighborhood.mem]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    obtain ⟨a, hva, rfl⟩ := (H.step_mem hD _ _).mp ha
    obtain ⟨b, hab, rfl⟩ := (H.step_mem hD _ _).mp hb
    obtain ⟨c, hbc, rfl⟩ := (H.step_mem hD _ _).mp hc
    exact ⟨c, (mem_cube ..).mpr ⟨a, hva, b, hab, hbc⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨a, ha, b, hb, he⟩ := (mem_cube ..).mp hu
    exact ⟨_, (H.step_mem hD _ _).mpr ⟨a, ha, rfl⟩, _, (H.step_mem hD _ _).mpr ⟨b, hb, rfl⟩,
      _, (H.step_mem hD _ _).mpr ⟨u, he, rfl⟩, rfl⟩

theorem Presents.reciprocal (hs : ∀ v u, u ∈ N v → v ∈ N u)
    (A : Format) (f : B (m + (h + 1)) → A.obj) :
    Fmt.Reciprocal A (fun i => (neighbors h D X i, f i)) := by
  intro x j hj
  by_cases hx : x ∈ Set.range (host p h)
  · obtain ⟨v, rfl⟩ := hx
    obtain ⟨u, hu, he⟩ := (H.mem hD v _).mp ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := (H.mem hD u _).mpr ⟨v, cube_symm _ (near_symm hs D) _ _ hu, rfl⟩
    rw [he] at hi
    exact ⟨i, hi, fun _ hk => Neighborhood.unique hk hi hj.symm⟩
  · exact (hj (H.idle_neighbors hx j)).elim

omit H hD

def select (test : B d → Bool) : B d :=
  if test 0 then 0 else if h : ∃ i, test i = true then h.choose else 0

theorem select_spec (test : B d → Bool) (h : ∃ i, test i = true) : test (select test) = true := by
  unfold select
  split
  · assumption
  · exact h.choose_spec

def index (g : B m → B d → B m) (x y : B m) : B d :=
  select (fun i => decide (g x i = y))

include H hD in
theorem Presents.nav (x y : Site V h) (hy : y ∈ cube (near N D) x) :
    let g := neighbors h D X
    g (host p h x) (index g (host p h x) (host p h y)) = host p h y := by
  obtain ⟨i, hi⟩ := (H.mem hD x _).mpr ⟨y, hy, rfl⟩
  exact of_decide_eq_true (select_spec (fun i => decide (neighbors h D X (host p h x) i = host p h y)) ⟨i, decide_eq_true hi⟩)

end Unification.OmegaNetworks.Compression.Assembly.Child
end

/-! # The grouping record at a host and group index -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Group
open Coloring

abbrev Flags (d : ℕ) := Format.vec d (.pair .bit .bit)
abbrev Parcel (d a h b : ℕ) := Format.pair .bit (.pair (Flags d) (.vec a (.vec h (.addr b))))
abbrev Input (m d a h b : ℕ) := Fmt.bank m d (Parcel d a h b)
abbrev Patches (m d a h b : ℕ) := Format.vec (m + a) (Patch ((d + 1) * h) h b)

variable {m d a h b : ℕ} (X : (Input m d a h b).obj)

def hosts := Neighborhood.expand h (fun j => (X j).1)

def links (y z : B m) : Bool × Bool :=
  (decide (∃ j, (X y).1 j = z ∧ ((X y).2.2.1 j).1 = true),
   decide (∃ j, (X y).1 j = z ∧ ((X y).2.2.1 j).2 = true))

def patches : (Patches m d a h b).obj := fun t =>
  let i := Match.rowIndex m a t
  let p := hosts X i.1
  ((X i.1).2.1, fun j k => links X (p j) (p k), fun j => (X (p j)).2.2.2 i.2)

end Unification.OmegaNetworks.Compression.Assembly.Group
end

/-! # Interpreting the live rows of a grouping controller -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Group

open Coloring Packing Neighborhood
open scoped Classical

variable {V : Type} {m d a h b Δ D : ℕ}

def embed (g : V ↪ B m) (a : ℕ) : V × Cell a ↪ B (m + a) :=
  (g.prodMap (cellIndex a).toEmbedding).trans (Match.rowIndex m a).symm.toEmbedding

@[simp] theorem row_embed (g : V ↪ B m) (x : V × Cell a) :
    Match.rowIndex m a (embed g a x) = (g x.1, cellIndex a x.2) :=
  (Match.rowIndex m a).apply_symm_apply _

private theorem pad_reach {q : B m → B d → B m} {x y : B m} {r t : ℕ}
    (hp : Reach q r x y) (h : r ≤ t) : Reach q t x y := by
  induction t, h using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih => exact ih.tail (.inl rfl)

private theorem delay_pos (C : V → Finset V) (hΔ : 0 < Δ) (hD : 0 < D) (x y : V) :
    0 < delay C Δ D x y := by
  apply Nat.mul_pos (by decide : 0 < 32)
  apply Nat.clog_pos (by decide)
  split_ifs <;> omega

variable (X : (Input m d a h b).obj) (g : V ↪ B m)
  (E C : V → Finset V) (l : V × Cell a → Cell h → ℝ) (f : B b → ℝ)

/-- The two masks distinguish graph edges and core edges from padding.
The address of every neighbor of a live host is itself live. -/
structure Presents : Prop where
  live : ∀ i, (X i).2.1 = true ↔ i ∈ Set.range g
  closed : ∀ v j, (X (g v)).1 j ∈ Set.range g
  edge : ∀ v y, y ∈ E v ↔ ∃ j, (X (g v)).1 j = g y ∧ ((X (g v)).2.2.1 j).1 = true
  core : ∀ v y, y ∈ C v ↔ ∃ j, (X (g v)).1 j = g y ∧ ((X (g v)).2.2.1 j).2 = true
  load : ∀ v i j, f ((X (g v)).2.2.2 (cellIndex a i) (cellIndex h j)) = l (v, i) j

variable {X g E C l f} (H : Presents X g E C l f)
include H

private theorem live_reach {k : ℕ} {x y : B m}
    (hw : Reach (fun i => (X i).1) k x y) (hx : x ∈ Set.range g) : y ∈ Set.range g := by
  induction k generalizing x with
  | zero => exact hw ▸ hx
  | succ k ih =>
    obtain ⟨z, hz, hw⟩ := hw
    refine ih hw ?_
    rcases hz with rfl | ⟨i, rfl⟩
    · exact hx
    · obtain ⟨v, rfl⟩ := hx
      exact H.closed v i

private theorem walk_reach (hΔ : 0 < Δ) (hD : 0 < D) {v y : V × Cell a} {k : ℕ}
    (hw : Walk (inGroup a E) (delay (inGroup a C) Δ D) v k y) :
    Reach (fun i => (X i).1) k (g v.1) (g y.1) := by
  induction hw with
  | root => rfl
  | @edge k p q _ he ih =>
    obtain ⟨j, hj, _⟩ := (H.edge _ _).mp ((mem_inGroup ..).mp he).1
    have := delay_pos (inGroup a C) hΔ hD p q
    exact pad_reach (ih.tail (.inr ⟨j, hj⟩)) (by omega)

theorem Presents.represents (hΔ : 0 < Δ) (hD : 0 < D) :
    Represents (inGroup a E) (delay (inGroup a C) Δ D) l Δ D f (patches X) (embed g a) := by
  constructor
  · intro i
    change (X (Match.rowIndex m a i).1).2.1 = true ↔ _
    rw [H.live]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨(v, (cellIndex a).symm (Match.rowIndex m a i).2), (Match.rowIndex m a).injective ?_⟩
      simp [hv]
    · rintro ⟨v, rfl⟩
      exact ⟨v.1, by rw [row_embed]⟩
  intro v
  have hs (i) : hosts X (g v.1) i ∈ Set.range g :=
    live_reach H (Neighborhood.mem.mp ⟨i, rfl⟩) ⟨v.1, rfl⟩
  choose y hy using hs
  let p i := (y i, v.2)
  have hp : p 0 = v := Prod.ext (g.injective ((hy 0).trans Neighborhood.origin)) rfl
  let q := patches X (embed g a v)
  have ha (i j) : j ∈ graph q i ↔ p j ∈ inGroup a E (p i) := by
    simp only [graph, Finset.mem_filter, Finset.mem_univ, true_and, q, patches, row_embed,
      ← hy, links, decide_eq_true_eq, mem_inGroup, p, and_true]
    exact (H.edge _ _).symm
  have hc (i j) : j ∈ Group.core q i ↔ p j ∈ inGroup a C (p i) := by
    simp only [Group.core, Finset.mem_filter, Finset.mem_univ, true_and, q, patches, row_embed,
      ← hy, links, decide_eq_true_eq, mem_inGroup, p, and_true]
    exact (H.core _ _).symm
  refine ⟨p, hp, ⟨?_, ?_⟩, ?_⟩
  · intro i j hj
    refine ⟨(ha i j).mp hj, ?_⟩
    change delay (Group.core q) Δ D i j = _
    simp only [delay, hc]
    split <;> rfl
  · intro i j k hw he hk
    have hr := pad_reach (walk_reach H hΔ hD (hw.edge he)) hk.le
    rw [hp] at hr
    obtain ⟨t, ht⟩ := Neighborhood.mem.mpr hr
    have eq : p t = j :=
      Prod.ext (g.injective ((hy t).trans ht)) ((mem_inGroup ..).mp he).2.symm
    exact ⟨t, (ha i t).mpr (eq ▸ he), eq⟩
  · funext i j
    simp only [Group.load, patches, row_embed, ← hy, H.load, Function.comp_apply, p]

end Unification.OmegaNetworks.Compression.Assembly.Group
end

/-! # Computing the child contact lists -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Child

open Coloring Install
open scoped Classical

variable {m d h D : ℕ}

/-- The seat of a candidate is fixed by the output index. Each output
bit reads an activity flag and at most one parent-address bit. -/
theorem step_depends :
    Depends ((Neighborhood.Rows (m + (h + 1)) (d + width h D)).code ∘
      step h D ∘ (Input m d).code.symm) 2 := by
  rintro ⟨i, j, b⟩
  let p := Match.rowIndex m (h + 1) i
  let q := Match.rowIndex d (width h D) j
  let T := Input m d
  let r (x : T.pins → Bool) := T.code.symm x p.1 q.1
  let flag : T.pins := (p.1, q.1, .inl ())
  obtain ⟨k, hk⟩ := Match.append_pin m (h + 1) b
  let bit : T.pins := k.elim (fun z => (p.1, q.1, .inr z)) (fun _ => flag)
  refine ⟨{flag, bit}, Finset.card_le_two, fun x y he => ?_⟩
  have flags (v : T.pins → Bool) : (r v).1 = v flag :=
    congrFun (T.code.apply_symm_apply v) flag
  have parent (v : T.pins → Bool) (z : slots (word m)) :
      (Format.addr m).code (r v).2 z = v (p.1, q.1, .inr z) :=
    congrFun (T.code.apply_symm_apply v) (p.1, q.1, .inr z)
  have selected : (r x).1 = (r y).1 := by rw [flags, flags, he flag (by simp)]
  let out (v : T.pins → Bool) :=
    if (r v).1 then (seat h D p.2 q.2).elim i (fun z => (Match.rowIndex m (h + 1)).symm ((r v).2, z))
    else i
  change (Format.addr _).code (out x) b = (Format.addr _).code (out y) b
  unfold out
  rw [selected]
  split
  · cases seat h D p.2 q.2 with
    | none => rfl
    | some z =>
      simp only [Option.elim_some, hk]
      have hbit := he bit (by simp)
      cases k with
      | inl k => simpa only [Sum.elim_inl, parent, bit] using hbit
      | inr k => rfl
  · rfl

variable (F : Type) [Field F]

/-- Construct the one-step graph and then enumerate the third neighborhood. -/
theorem cheap (m d h D : ℕ) :
    Cheap F (m + (h + 1)) (m + (h + 1) + 2 ^ nextWidth h D d)
      (Input m d) (Neighborhood.Rows (m + (h + 1)) (nextWidth h D d)) (neighbors h D) 201 := by
  let M := m + (h + 1)
  let n := d + width h D
  let t := M + 2 ^ nextWidth h D d
  have hn : 2 ^ n ≤ 100 + t := by
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n ≤ nextWidth h D d by unfold n nextWidth; omega)
    unfold t
    omega
  have hd : 2 ^ d ≤ 100 + t :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right d _)).trans hn
  have hM : M ≤ 100 + t := (Nat.le_add_right M _).trans (Nat.le_add_left _ _)
  have hm : 1 + m ≤ 100 + t := (show 1 + m ≤ M by unfold M; omega).trans hM
  have hm' : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hi : (Input m d).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_pair, Format.width_bit, Format.width_addr,
      pow_two]
    exact Nat.mul_le_mul hm' (Nat.mul_le_mul hd hm)
  have ho : (Neighborhood.Rows M n).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hM)
  have stepCheap : Cheap F M t (Input m d) (Neighborhood.Rows M n) (step h D) 3 := by
    refine ⟨_, step_depends.bnet F, ?_⟩
    change (Input m d).width + (Neighborhood.Rows M n).width +
      ((Input m d).width + 68 * (Neighborhood.Rows M n).width) ≤ _
    calc
      _ ≤ 100 * (2 ^ M * (100 + t) ^ 2) := by omega
      _ ≤ _ := by
        rw [mul_comm 100, pow_succ (100 + t) 2, ← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right 100 t)
  exact stepCheap.comp (Neighborhood.cheap F M n 3 (by decide))

end Unification.OmegaNetworks.Compression.Assembly.Child
end
