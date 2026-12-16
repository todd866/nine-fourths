-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardBins
import Unification.OmegaNetworks.HardBudget
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Compact initial stacks

Use one product table at each original station in each block. Keep all
old wires, including loops, and expose the copies in the original order.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Stack
open Finset Packing Transcript
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h u n : ℕ}

abbrev tensor (B : Table F) (u : ℕ) : Table F :=
  ⟨copies B.1 u, copies B.2.1 u, fun x y => ∏ i : Fin u,
    B.2.2 ((bits B.1).symm (fun k => bits (copies B.1 u) x ((Diagonal.port B.1 u).symm (i, k))))
      ((bits B.2.1).symm (fun k => bits (copies B.2.1 u) y ((Diagonal.port B.2.1 u).symm (i, k))))⟩

def pin (B : Table F) (u : ℕ) : Ports (tensor B u) ≃ Fin u × Ports B :=
  ((Diagonal.port B.1 u).sumCongr (Diagonal.port B.2.1 u)).trans
    (Equiv.prodSumDistrib _ _ _).symm

theorem sample_tensor (B : Table F) (u : ℕ) (z : Ports (tensor B u) → Bool) :
    sample (tensor B u) z = ∏ i : Fin u, sample B (fun p => z ((pin B u).symm (i, p))) := by
  unfold sample tensor
  simp only [Equiv.apply_symm_apply]
  rfl

variable (G : Diagram F a b) (c : Cell h × Fin u ≃ Fin n)

private def unpack (W : G.V → Wire) :
    (Σ v : Cell h × G.V, slots (copies (W v.2) u)) ≃
      (Σ v : (Cell h × Fin u) × G.V, slots (W v.2)) where
  toFun q :=
    let p := Diagonal.port (W q.1.2) u q.2
    ⟨((q.1.1, p.1), q.1.2), p.2⟩
  invFun q := ⟨(q.1.1.1, q.1.2), (Diagonal.port (W q.1.2) u).symm (q.1.1.2, q.2)⟩
  left_inv q := by simp
  right_inv q := by obtain ⟨⟨⟨i, t⟩, v⟩, k⟩ := q; simp

abbrev gathered : Diagram F (copies a n) (copies b n) where
  V := Cell h × G.V
  E := (G.replicate c).E
  table v := tensor (G.table v.2) u
  src := (unpack G (fun v => (G.table v).1)).trans (G.replicate c).src
  dst := (unpack G (fun v => (G.table v).2.1)).trans (G.replicate c).dst

private theorem gather_src (i : Cell h) (t : Fin u) (v : G.V) (p : slots (G.table v).1) :
    (gathered G c).src ⟨(i, v), (Diagonal.port (G.table v).1 u).symm (t, p)⟩ =
      (G.replicate c).src ⟨((i, t), v), p⟩ := by simp [gathered, unpack, Equiv.trans_apply]

private theorem gather_dst (i : Cell h) (t : Fin u) (v : G.V) (p : slots (G.table v).2.1) :
    (gathered G c).dst ⟨(i, v), (Diagonal.port (G.table v).2.1 u).symm (t, p)⟩ =
      (G.replicate c).dst ⟨((i, t), v), p⟩ := by simp [gathered, unpack, Equiv.trans_apply]

private theorem vertex_gathered (x : Val (copies a n)) (y : Val (copies b n))
    (z : (G.replicate c).E → Bool) (i : Cell h) (v : G.V) :
    (gathered G c).vertex x y z (i, v) = ∏ t, (G.replicate c).vertex x y z ((i, t), v) := by
  unfold Diagram.vertex
  dsimp only [gathered, tensor]
  simp only [Equiv.apply_symm_apply]
  refine prod_congr rfl fun t _ => ?_
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext p
  · exact congrArg _ (gather_src G c i t v p)
  · exact congrArg _ (gather_dst G c i t v p)

theorem eval_gathered : (gathered G c).eval = (G.replicate c).eval := by
  funext x y
  unfold Diagram.eval
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.prod_prod_type, vertex_gathered]
  exact prod_congr rfl fun _ _ => prod_comm

end Unification.OmegaNetworks.BatchDescent.Stack
end

/-!
# A trivalent network with its exterior bits held fixed

Use two host positions per original station. One holds all copies
in the current block, the other holds their exterior ends. The
frozen charge is exactly the number of exterior bits.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Stack
open Classical Finset Packing Rounds.Stack

variable {F : Type} {a b : Wire} (G : Diagram F a b)

private theorem other_other (e : G.End) : other G (other G e) = e := by
  rcases e with (i|e)|(i|e) <;> rfl

def near (v : G.V) : Finset G.V :=
  insert v ((univ.filter (fun e => G.station e = v)).image (fun e => G.station (other G e)))

theorem near_symm (v w : G.V) (h : w ∈ near G v) : v ∈ near G w := by
  simp only [near, mem_insert, mem_image, mem_filter, mem_univ, true_and] at h ⊢
  rcases h with rfl|⟨e, hv, hw⟩
  · exact .inl rfl
  · exact .inr ⟨other G e, hw, by rw [other_other, hv]⟩

theorem card_near (v : G.V) : (near G v).card ≤ G.arity v + 1 := by
  rw [← G.degree, Fintype.card_subtype]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

theorem target_mem (e : G.E) : G.target e ∈ near G (G.source e) :=
  mem_insert_of_mem (mem_image.mpr ⟨.inl (.inr e), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)

def adjacent (v : G.V × Bool) := (near G v.1) ×ˢ (univ : Finset Bool)

theorem adj_symm (v w) (h : w ∈ adjacent G v) : v ∈ adjacent G w :=
  mem_product.mpr ⟨near_symm G _ _ (mem_product.mp h).1, mem_univ _⟩

theorem adj_size (ht : G.Trivalent) (v) : (adjacent G v).card ≤ 8 := by
  rw [adjacent, card_product, card_univ, Fintype.card_bool]
  exact Nat.mul_le_mul_right 2 ((card_near G v.1).trans (Nat.add_le_add_right (ht v.1) 1))

abbrev Outer (a b : Wire) := slots a ⊕ slots b

def fringe (a b : Wire) : Fringe a b (Outer a b) where
  tensor := id
  charge _ := 1
  cover t := by simp
  scale := 1
  pos := zero_lt_one
  le := le_rfl

theorem fringe_total (a b : Wire) : (fringe a b).Z = wd a + wd b := by
  simp [Fringe.Z, Fringe.reserve, fringe, Outer]

variable [Field F] {h n u : ℕ} (c : Cell h × Fin u ≃ Fin n)

def locate (s : Bool) (v : (gathered G c).V) : (G.V × Bool) × Cell h := ((v.2, s), v.1)

def groups : HostNet F (fringe (copies a n) (copies b n)) h u where
  diagram := gathered G c
  V := G.V × Bool
  E := G.E × Cell h
  src e := (G.source e.1, false)
  dst e := (G.target e.1, false)
  ix := Prod.snd
  units := {
    place := locate G c false
    bits := (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm
    left := fun ⟨_, _⟩ => rfl
    right := fun ⟨_, _⟩ => rfl }
  park := locate G c true ∘ portEnd (gathered G c)
  frozen p := p.2 = true
  N := adjacent G
  C := adjacent G
  ns := adj_symm G
  cs := adj_symm G
  sub _ := Subset.rfl
  kept _ := rfl
  core _ := ⟨Bool.false_ne_true, Bool.false_ne_true⟩
  edge e := mem_product.mpr ⟨target_mem G e.1, mem_univ _⟩
  tether _ := ⟨Bool.false_ne_true, rfl, mem_product.mpr ⟨mem_insert_self _ _, mem_univ _⟩⟩

private theorem arity_sum (ht : G.Trivalent) (s : Bool) (v : (G.V × Bool) × Cell h) :
    push (locate G c s) (fun i => ((gathered G c).arity i : ℝ)) v ≤
      if s = v.1.2 then 3 * u else 0 := by
  have bound (i : (gathered G c).V) : ((gathered G c).arity i : ℝ) ≤ 3 * u := by
    have he : (gathered G c).arity i = u * G.arity i.2 := by
      simp only [Diagram.arity, wd_copies, mul_add]
    rw [he, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht i.2)) (Nat.cast_nonneg _)
  refine (push_le_push _ bound v).trans ?_
  unfold push
  change (∑ i : Cell h × G.V, @ite ℝ (((i.2, s), i.1) = v) (propDecidable _) (3 * u) 0) ≤ _
  obtain ⟨⟨z, r⟩, i⟩ := v
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  by_cases eq : s = r <;> simp [eq, ite_and]

theorem bounded (ht : G.Trivalent) : (groups G c).Bounded 8 8 (3 * u) := by
  refine ⟨adj_size G ht, adj_size G ht, fun v i => ?_⟩
  rw [(groups G c).load_eq (v, i)]
  simp only [show (groups G c).past (v, i) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero]
  change push (locate G c false) _ (v, i) +
    1 * push (locate G c true ∘ portEnd (gathered G c)) (fun _ => 1) (v, i) ≤ _
  rw [one_mul, ← port_load]
  have h₁ := arity_sum G c ht false (v, i)
  have h₂ := arity_sum G c ht true (v, i)
  rw [site_arity] at h₂
  refine (add_le_add h₁ ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans h₂)).trans_eq ?_
  cases v.2 <;> simp

end Unification.OmegaNetworks.BatchDescent.Stack
end

section
/-!
# Fixed-length simultaneous dictionary lookup

A length cap on the address permits all table values, even zero. The
only additional gate is one sorting relation in the permitted range.
-/

namespace Unification.OmegaNetworks.BatchDescent
open Lookup

variable {F : Type} [Field F] {w u : ℕ}

theorem lookup (a : Wire) (f : Val a → F) (hbig : w ≤ wd a)
    (hsmall : wd a + 1 ≤ 2 * w)
    (harity : 2 * 2 ^ (wd a + 1) * (2 * wd a + 2) ≤ u) (hu : 3 ≤ u) :
    ∃ s ≤ 10000 * 2 ^ (wd a) * (1 + wd a),
      Wide F u (SortTables F w) (tree (wd a) a) .unit
        (fun x _ => ((flatten (wd a) x).map f).prod) s := by
  let t := wd a
  let L := SortTables F w
  let _ := keyOrder a
  let _ := rowOrder a
  obtain ⟨z, hn, hall, he⟩ := sort_dict a (row_query a) (row_key a)
  have hr : wd (row a) = 2 * t + 2 := by simp [wd, t]; omega
  have cmp : Fast F (row a) := (row_compare F a).mono (by rw [hr]; omega)
  have hd : Processor.arity (sorter F (row a) (t + 1)) = 2 * 2 ^ (t + 1) * (2 * t + 2) := by
    rw [arity_sorter, hr]
  have ok : sorter F (row a) (t + 1) ∈ L :=
    ⟨t + 1, row a, inferInstance, cmp, by omega, hsmall, by omega, by omega, rfl⟩
  have hs : DWide F u L (tree (t + 1) (row a)) (tree (t + 1) (row a))
      (sortTree (t + 1)) (1 + 2 * 2 ^ (t + 1) * (2 * t + 2)) := by
    rw [← hd]
    exact ⟨_, le_rfl, Wide.table _ _ _ (hd.trans_le harity) (.inr ok)⟩
  have prep := (queries_net F a t).par (dict_net F a t z)
  have accept := ((DWide.of_dnet hu prep).comp hs).comp (DWide.of_dnet hu (scan_net F a (t + 1)))
  obtain ⟨v, hv, check⟩ := accept
  have pin := Wide.table (K := F) (labels := L) .bit .unit (fun b _ => if b then 1 else 0)
    (show wd .bit + wd .unit ≤ u by simp only [wd]; omega) (.inl (by decide))
  have valid : Wide F u L (.pair (tree t a) (tree t (count a))) .unit
      (fun y _ => if expected a (flatten t y.1) t z = y.2 then 1 else 0) (v + 2) := by
    convert check.comp pin using 1 <;> try rfl
    funext y _
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have eqn : scan a (t + 1) (sortTree (t + 1) (queries a t y.1, dict a t z y.2)) =
        decide (expected a (flatten t y.1) t z = y.2) := by
      unfold scan
      rw [he, fold_dict a (flatten t y.1) t z y.2 true, Bool.true_and]
    simp only [eqn, decide_eq_true_eq]
  obtain ⟨r, hc, weights⟩ := (weights_net F a f t z).includeWide (L := L) hu
  have out := ((valid.par weights).pre (.unit' _)).trace
  refine ⟨v + 2 + r, ?_, ?_⟩
  · have h2 : 0 < 2 ^ t := pow_pos (by decide) _
    simp only [hr, pow_succ] at hv
    change v + 2 + r ≤ 10000 * 2 ^ t * (1 + wd a)
    dsimp only [t] at *
    nlinarith only [h2, hv, hc]
  · simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      t, weight_lookup a f _ z hn hall] using out

end Unification.OmegaNetworks.BatchDescent
end

/-!
# A common lookup table for partial batches

Reserve one bit of the address as an enable bit. Inactive rows
contribute one and require no inverse, even when table entries vanish.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Classical Finset Install Transcript

variable {F X I R : Type} [Field F] [Fintype X] [Fintype I] [Fintype R]

omit [Fintype X] in
theorem tap_depends {Y : Type} (read : Y → X ⊕ Bool) :
    Depends (fun x => Sum.elim x id ∘ read) 1 := by
  intro i
  cases h : read i with
  | inl t => exact ⟨{t}, by simp, fun x y he => by simp [h, he t (by simp)]⟩
  | inr v => exact ⟨∅, by simp, fun x y _ => by simp [h]⟩

/-- A batch of at most `2^j` independent, partially hardwired calls. -/
theorem dictionary {w j u : ℕ} (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (hI : Fintype.card I < j) (hR : Fintype.card R ≤ 2 ^ j)
    (k : (I → Bool) → F) (r : R → I → X ⊕ Bool) :
    WideWeight F u (SortTables F w)
      (fun x => ∏ p, k (Sum.elim x id ∘ r p))
      (4 * Fintype.card X + 11000 * 2 ^ j * (1 + j)) := by
  let b := word j
  let names : Option I ↪ slots (word j) :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hI)).some
  let row : R ↪ Fin (2 ^ j) := (Function.Embedding.nonempty_of_card_le (by simpa using hR)).some
  let data (p : R) (i : Option I) : X ⊕ Bool := i.elim (.inr true) (r p)
  let taps := Function.extend row
    (fun p => Function.extend names (data p) (fun _ => .inr false)) (fun _ _ => .inr false)
  let f (x : Val (word j)) := if bits b x (names none) then k (fun i => bits b x (names (some i))) else 1
  have all (x : X → Bool) :
      (∏ i : Fin (2 ^ j), f ((bits b).symm (Sum.elim x id ∘ taps i))) =
        ∏ p, k (Sum.elim x id ∘ r p) := by
    rw [← prod_subset (subset_univ (univ.image row))]
    · rw [prod_image row.injective.injOn]
      refine prod_congr rfl fun p _ => ?_
      simp only [f, taps, Equiv.apply_symm_apply, Function.comp_apply,
        row.injective.extend_apply, names.injective.extend_apply, data, Option.elim_none,
        Option.elim_some, Sum.elim_inr, id_eq, ite_true]
      rfl
    · intro i _ hi
      have hn : ¬∃ p, row p = i := by simpa only [mem_image, mem_univ, true_and] using hi
      simp [taps, Function.extend_apply' _ _ _ hn, f]
  have hlookup := lookup (word j) f (w := w) (u := u)
    (by simpa using hj) (by simpa using hj') (by simpa using ha) hu
  rw [wd_word] at hlookup
  obtain ⟨m, hm, hnet⟩ := hlookup
  obtain ⟨L, hL⟩ := Layout.exists_tree (word j) j
  let read : Fin (2 ^ j) × slots (word j) → X ⊕ Bool := Function.uncurry taps
  intro a ix
  have g := (tap_depends read).bnet F a (tree j (word j)) ix L.positions
  obtain ⟨n, hn, net⟩ := DWide.of_dnet (L := SortTables F w) hu g
  refine ⟨n + m, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, OmegaNetworks.card_slots, wd_word, localCost] at hn
    change n ≤ 4 * (Fintype.card X + 34 * (2 ^ j * j)) at hn
    nlinarith only [hn, hm, Nat.zero_le (2 ^ j * j), Nat.zero_le (2 ^ j)]
  · have comp := net.comp hnet
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at comp
    convert comp using 1
    funext x _
    rw [← hL, List.map_ofFn, List.prod_ofFn]
    refine (all _).symm.trans ?_
    refine prod_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Layout.read, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rfl

end Unification.OmegaNetworks.BatchDescent
end

/-!
# Applying any number of beats to the trivalent input

The number of selectors is charged in the smallest bundle units,
independently of how many *bits* each unit carries. Tether names
remain separately recoverable through the preserved fringe.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Stack
open Packing

variable {F : Type} [Field F] {x y : Wire} {u h : ℕ}

def ordinal (h u : ℕ) : Cell h × Fin u ≃ Fin (2 ^ h * u) :=
  Fintype.equivOfCardEq (by simp [Cell])

abbrev start (G : Diagram F x y) (h u : ℕ) := groups G (ordinal h u)

theorem start_seats (G : Diagram F x y) :
    (start G h u).seats = 2 * Fintype.card G.V * 2 ^ h := by
  change Fintype.card (G.V × Bool) * 2 ^ h = _
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm (Fintype.card G.V)]

theorem start_width (G : Diagram F x y) :
    (start G h u).X = 2 ^ h * u * Fintype.card G.E := by
  change Fintype.card (G.E × Cell h) * u = _
  rw [Fintype.card_prod, card_cell]
  ring

theorem start_exact (G : Diagram F x y) :
    (start G h u).diagram.eval = power G.eval (2 ^ h * u) :=
  (eval_gathered G _).trans (G.eval_replicate _)

theorem reduce {b n e K : ℕ} {ρ C : ℝ} (R : Reduction F 8 3 b n e K ρ C) (hρ : ρ ≤ 1)
    (G : Diagram F x y) (hg : G.Trivalent) (M r a z : ℕ)
    (hsize : Fintype.card G.V + wd x + wd y ≤ M) (hz : 0 < z) (hu : u = b * z)
    (hh : a + n * r ≤ h) (hsl : 12 * K ≤ ρ * (2 : ℝ) ^ r) :
    let d := 2 ^ h * u
    (start G h u).Expands (K * (5 * 2 ^ h * M * b)) (fun Q : HostNet F _ a z =>
      Q.seats ≤ K * (2 * M * 2 ^ h) ∧ Q.Bounded 3 (8 ^ e) (K * (6 * (u : ℝ))) ∧
      Q.X ≤ (d : ℝ) * ((3 + C) * ρ * M + C * (wd x + wd y : ℕ)) ∧
      Q.seats ≤ K * (start G h u).seats ∧ Q.mass ≤ 10 * K * d * M ∧
      (∀ p, Q.past p ≤ 6 * u * K * 2 ^ r) ∧ (start G h u).Tracks Q K) := by
  let d := 2 ^ h * u
  let cap := 10 * K * d * M
  let H := (start G h u).reserve cap (r + 1)
  let L := { (fringe (copies x d) (copies y d)) with cap, discount := r + 1 }
  let σ := ρ * d * M / 2
  have hp := R.factor
  have hc := R.loss
  have hσ : 0 ≤ σ := by unfold σ; positivity
  have hV : Fintype.card G.V ≤ M := by omega
  have hE : Fintype.card G.E ≤ 3 * M := by have := G.volume_trivalent hg; omega
  have hS : H.seats ≤ 2 * M * 2 ^ h := by
    change (start G h u).seats ≤ _
    rw [start_seats]
    gcongr
  have hX : (H.X : ℝ) ≤ d * (3 * M : ℕ) := by
    change ((start G h u).X : ℝ) ≤ _
    rw [start_width, Nat.cast_mul]
    gcongr
  -- Active and frozen charges occupy disjoint sites. Half the slack
  -- suffices for the active part, leaving half for eliminated incidences.
  have reserve : L.reserve ≤ σ := by
    change (cap : ℝ) / (2 : ℝ) ^ (r + 1) ≤ ρ * d * M / 2
    rw [div_le_iff₀ (by positivity), pow_succ]
    have he : 10 * (K : ℝ) ≤ ρ * (2 : ℝ) ^ r := by linarith [Nat.cast_nonneg (α := ℝ) K]
    unfold cap
    push_cast
    linarith only [mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ d * M by positivity)]
  have hZ : L.Z + σ ≤ d * (wd x + wd y : ℕ) + ρ * d * M := by
    have he : L.Z = (fringe (copies x d) (copies y d)).Z + L.reserve := by
      unfold Fringe.Z
      rw [show (fringe (copies x d) (copies y d)).reserve = 0 by simp [Fringe.reserve, fringe],
        add_zero]
    rw [he, fringe_total, wd_copies, wd_copies]
    push_cast
    unfold σ at reserve ⊢
    linarith only [reserve]
  have hk : K ≤ 2 ^ r := by
    have : (K : ℝ) ≤ (2 : ℝ) ^ r := calc
      _ ≤ (12 : ℝ) * K := by linarith [Nat.cast_nonneg (α := ℝ) K]
      _ ≤ _ := hsl.trans (mul_le_of_le_one_left (by positivity) hρ)
    exact_mod_cast this
  have hslack : (K : ℝ) * (3 * u) * H.seats ≤ σ * (2 : ℝ) ^ r := calc
    _ ≤ (K : ℝ) * (3 * u) * (2 * M * 2 ^ h : ℕ) := by gcongr
    _ = (12 * K) * (d : ℝ) * M / 2 := by unfold d; push_cast; ring
    _ ≤ (ρ * (2 : ℝ) ^ r) * (d : ℝ) * M / 2 := by gcongr
    _ = _ := by unfold σ; ring
  have enough : H.X + (L.Z + σ) ≤ 5 * (d : ℝ) * M := calc
    _ ≤ (d : ℝ) * (3 * M : ℕ) + (d * (wd x + wd y : ℕ) + ρ * d * M) := add_le_add hX hZ
    _ ≤ (d : ℝ) * (3 * M : ℕ) + (d * (M : ℝ) + 1 * d * M) := by
      have hxy : wd x + wd y ≤ M := by omega
      gcongr
    _ = _ := by push_cast; ring
  have budget : H.X + (L.Z + σ) ≤ ((5 * 2 ^ h * M * b : ℕ) : ℝ) * z :=
    enough.trans_eq (by unfold d; rw [hu]; push_cast; ring)
  have empty : (start G h u).mass = 0 := by
    change ∑ _ : (start G h u).V × Cell h, (0 : ℕ) = 0
    simp
  have hb : H.Bounded 8 8 (3 * u) :=
    (bounded G (ordinal h u) hg).start_budget _ empty cap (r + 1)
  obtain ⟨I, _, Q, num, ev, ok⟩ := R.run H z r a 8 (5 * 2 ^ h * M * b) (3 * u) σ hz hu
    (by linarith [Nat.cast_nonneg (α := ℝ) u]) le_rfl hb hσ hh hk hslack budget
  -- Dropping the reserve preserves every weight and address in each diagram.
  refine ⟨I, inferInstance, fun i => (Q i).reserve 0 0, num, ev, fun i => ?_⟩
  obtain ⟨same, hs, hb, hx, hm, tk⟩ := ok i
  have hcap : (Q i).mass ≤ cap := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ (H.mass : ℝ) + 2 * (K : ℝ) * (H.X + (L.Z + σ)) := hm
      _ ≤ 0 + 2 * (K : ℝ) * (5 * (d : ℝ) * M) := by
        rw [show H.mass = 0 from empty, Nat.cast_zero]
        gcongr
      _ = (cap : ℝ) := by unfold cap; push_cast; ring
  have hpast (p : (Q i).V × Cell a) : (Q i).past p ≤ 6 * u * K * 2 ^ r := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ ((K : ℝ) * (3 * u)) * (2 : ℝ) ^ (r + 1) := hb.past _ hcap p
      _ = _ := by push_cast; ring
  refine ⟨same, hs.trans (Nat.mul_le_mul_left K hS),
    (hb.drop_budget _ 0).mono le_rfl le_rfl (by gcongr; norm_num), hx.trans ?_, hs, hcap, hpast, tk⟩
  calc
    _ ≤ ρ * ((d : ℝ) * (3 * M : ℕ)) + C * (d * (wd x + wd y : ℕ) + ρ * d * M) :=
      add_le_add (mul_le_mul_of_nonneg_left hX hp) (mul_le_mul_of_nonneg_left hZ hc)
    _ = _ := by unfold d; push_cast; ring

end Unification.OmegaNetworks.BatchDescent.Stack
end

/-!
# Addressing the exterior stacks after contraction

All bits of a stack stay together. The block coordinate is common
and linear. Slot numbers may change with the summand, but they are
relative to the *original* exterior station.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.HostNet
open Finset
open scoped Classical

theorem Preserves.code {F T : Type} {x y : Wire} {L : Fringe x y T} {h a u z K : ℕ}
    {G : HostNet F L h u} {Q : HostNet F L a z}
    (p : G.Preserves Q) (size : Q.seats ≤ K * G.seats) :
    ∃ f : Q.V ↪ G.V × Fin (K * 2 ^ (h - a)), ∀ t, (f (Q.park t).1).1 = (G.park t).1 := by
  obtain ⟨_, _, _, ⟨m, hm, _⟩, B, _, e, he⟩ := p
  by_cases hn : Nonempty G.V
  swap
  · let f : Q.V ↪ G.V × Fin (K * 2 ^ (h - a)) :=
      ⟨fun v => (hn ⟨(e v).1⟩).elim, fun v _ _ => (hn ⟨(e v).1⟩).elim⟩
    exact ⟨f, fun t => (hn ⟨(G.park t).1⟩).elim⟩
  have ha : a ≤ h := by
    have ht := Fintype.card_le_of_surjective m hm
    simpa only [card_cell, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] using ht
  have lim : Fintype.card B ≤ K * 2 ^ (h - a) := by
    unfold seats at size
    rw [Fintype.card_congr e, Fintype.card_prod, show (2 : ℕ) ^ h = 2 ^ (h - a) * 2 ^ a by
      rw [← pow_add, Nat.sub_add_cancel ha]] at size
    have hv : 0 < Fintype.card G.V * 2 ^ a := by
      exact Nat.mul_pos (Fintype.card_pos_iff.mpr hn) (by positivity)
    apply Nat.le_of_mul_le_mul_left _ hv
    simpa only [mul_assoc, mul_left_comm, mul_comm] using size
  obtain ⟨g⟩ : Nonempty (B ↪ Fin (K * 2 ^ (h - a))) := Function.Embedding.nonempty_of_card_le (by simpa)
  exact ⟨e.toEmbedding.trans ((Function.Embedding.refl _).prodMap g), he⟩

end Unification.OmegaNetworks.Packing.HostNet

namespace Unification.OmegaNetworks.BatchDescent.Stack
open Packing Finset
open scoped Classical

def bit (h u : ℕ) (x y : Wire) :
    ((Cell h × Fin u) × Outer x y) ≃ Outer (copies x (2 ^ h * u)) (copies y (2 ^ h * u)) :=
  ((ordinal h u).prodCongr (.refl _)).trans <|
    (Equiv.prodSumDistrib _ _ _).trans ((Diagonal.port x _).symm.sumCongr (Diagonal.port y _).symm)

variable {F : Type} [Field F] {x y : Wire} {h u a z K : ℕ} (G : Diagram F x y)

private theorem start_locate (side : Bool) (i : Outer x y) (s : Cell h) (t : Fin u) :
    locate G (ordinal h u) side (portEnd (start G h u).diagram (bit h u x y ((s, t), i))) = ((portEnd G i, side), s) := by
  cases i with
  | inl i =>
    let q := (Diagonal.port x (2 ^ h * u)) ((Diagonal.port x (2 ^ h * u)).symm ((ordinal h u) (s, t), i))
    change (((G.src.symm (.inl q.2)).1, side), ((ordinal h u).symm q.1).1) = _
    simp [q, portEnd]
  | inr i =>
    let q := (Diagonal.port y (2 ^ h * u)) ((Diagonal.port y (2 ^ h * u)).symm ((ordinal h u) (s, t), i))
    change (((G.dst.symm (.inl q.2)).1, side), ((ordinal h u).symm q.1).1) = _
    simp [q, portEnd]

theorem start_far (i : Outer x y) (s : Cell h) (t : Fin u) :
    (start G h u).units.place (portEnd (start G h u).diagram (bit h u x y ((s, t), i))) =
      ((portEnd G i, false), s) :=
  start_locate G false i s t

theorem start_park (i : Outer x y) (s : Cell h) (t : Fin u) :
    (start G h u).park (bit h u x y ((s, t), i)) = ((portEnd G i, true), s) :=
  start_locate G true i s t

variable (Q : HostNet F (fringe (copies x (2 ^ h * u)) (copies y (2 ^ h * u))) a z)

structure Holders (K : ℕ) where
  block : Cell h →ₗ[ZMod 2] Cell a
  onto : Function.Surjective block
  host : Outer x y → Cell h → Q.V
  core : Outer x y → Cell h → Q.V
  code : Q.V ↪ (G.V × Bool) × Fin (K * 2 ^ (h - a))
  park : ∀ i s t, Q.park (bit h u x y ((s, t), i)) = (host i s, block s)
  tip : ∀ i s t, Q.units.place (portEnd Q.diagram (bit h u x y ((s, t), i))) = (core i s, block s)
  original : ∀ i s, (code (host i s)).1 = (portEnd G i, true)

theorem holders (hu : 0 < u) (same : (start G h u).Preserves Q)
    (size : Q.seats ≤ K * (start G h u).seats) : Nonempty (Holders G Q K) := by
  obtain ⟨code, hcode⟩ := same.code size
  obtain ⟨o, ho, ht, ⟨b, hb, he⟩, _⟩ := same
  let core i s := (o ((portEnd G i, false), s)).1
  let host i s := (o ((portEnd G i, true), s)).1
  have park i s t : Q.park (bit h u x y ((s, t), i)) = (host i s, b s) := by
    rw [ho, Function.comp_apply, start_park]
    exact Prod.ext rfl (he _)
  have tip i s t : Q.units.place (portEnd Q.diagram (bit h u x y ((s, t), i))) = (core i s, b s) := by
    rw [ht, show (start G h u).units.place _ = _ from start_locate G false i s t]
    exact Prod.ext rfl (he _)
  refine ⟨⟨b, hb, host, core, code, park, tip, fun i s => ?_⟩⟩
  have eq := hcode (bit h u x y ((s, ⟨0, hu⟩), i))
  rw [park, start_park] at eq
  exact eq

omit [Field F] in
private theorem original_names (w : G.V) :
    (univ.filter fun i : Outer x y => portEnd G i = w).card ≤ G.arity w := by
  have ha := site_arity G id w
  rw [port_load] at ha
  simp only [Function.id_comp, push, sum_boole, id_eq, sum_ite_eq', mem_univ, ite_true] at ha
  exact_mod_cast le_trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) _)) ha.ge

omit [Field F] in
theorem Holders.names (p : Holders G Q K) (ht : G.Trivalent) (v : Q.V) :
    (univ.filter fun i : Outer x y => ∃ s, p.host i s = v).card ≤ 3 := by
  let w := (p.code v).1.1
  have sub : (univ.filter fun i : Outer x y => ∃ s, p.host i s = v) ⊆
      univ.filter (fun i => portEnd G i = w) := by
    intro i hi
    obtain ⟨s, h⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst ((p.original i s).symm.trans
      (congrArg (fun v => (p.code v).1) h))⟩
  refine (card_le_card sub).trans (le_trans ?_ (ht w))
  exact original_names G w

variable {G Q} {k : ℕ} (p : Holders G Q K)

private theorem Holders.pair (i : Outer x y) (s : Cell h) (t : Fin u) :
    let e := bit h u x y ((s, t), i)
    (start G h u).tip e = (portEnd G i, false) ∧ Q.tip e = p.core i s :=
  ⟨congrArg Prod.fst (start_locate G false i s t), congrArg Prod.fst (p.tip i s t)⟩

/-- All copies of one original input have a short menu of core sites. -/
theorem Holders.reach (hu : 0 < u) (tk : (start G h u).Tracks Q k) (i : Outer x y) :
    (univ.image (p.core i)).card ≤ k * 2 ^ (h - a) := by
  refine (card_le_card ?_).trans (tk.2 (portEnd G i, false))
  intro v hv
  obtain ⟨s, _, rfl⟩ := mem_image.mp hv
  exact (HostNet.mem_reach _ _).mpr ⟨_, p.pair i s ⟨0, hu⟩⟩

/-- At most three original exterior names can originate at each old site. -/
theorem Holders.origins (hg : G.Trivalent) (hu : 0 < u) (tk : (start G h u).Tracks Q k)
    (v : Q.V) :
    (univ.filter fun i : Outer x y => ∃ s, p.core i s = v).card ≤ 3 * k := by
  let names (w : (start G h u).V) := univ.filter fun i : Outer x y => portEnd G i = w.1
  have bound w : (names w).card ≤ 3 := (original_names G w.1).trans (hg _)
  have sub : (univ.filter fun i : Outer x y => ∃ s, p.core i s = v) ⊆
      (Q.reach (start G h u) v).biUnion names := by
    intro i hi
    obtain ⟨s, hs⟩ := (mem_filter.mp hi).2
    have he := p.pair i s ⟨0, hu⟩
    have hit : (portEnd G i, false) ∈ Q.reach (start G h u) v :=
      (HostNet.mem_reach _ _).mpr ⟨_, he.2.trans hs, he.1⟩
    exact mem_biUnion.mpr ⟨_, hit, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum (fun q _ => bound q)).trans ?_))
  rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (tk.1 v)

end Unification.OmegaNetworks.BatchDescent.Stack
end

section
/-!
# Matching uniquely addressed messages

The active and direction bits precede the payload and identifier.
Only the two flags and the identifier are sent through the ordinary
sorting network. Reversing active directions must permute the full
records, so both ends carry identical data.
-/

namespace Unification.OmegaNetworks.Transcript.Messages

abbrev row (H w : ℕ) := word (H + w + 2)

def identifier (H : ℕ) : (w : ℕ) → Val (word (H + w)) → Val (word H)
  | 0, x => x
  | w + 1, x => identifier H w x.2

def header (H w : ℕ) (x : Val (row H w)) : Val (word (H + 2)) :=
  (x.1, x.2.1, identifier H w x.2.2)

def reverse (H w : ℕ) (x : Val (row H w)) : Val (row H w) :=
  (x.1, if x.1 then !x.2.1 else x.2.1, x.2.2)

def valid (j H w : ℕ) (x : Val (tree j (row H w))) : Prop :=
  ((flatten j x).map (header H w)).Nodup ∧ ((flatten j x).map (reverse H w)).Perm (flatten j x)

theorem reverse_involutive (H w : ℕ) : Function.Involutive (reverse H w) := by
  rintro ⟨_ | _, b, y⟩ <;> simp [reverse]

theorem valid_iff (j H w : ℕ) (x : Val (tree j (row H w))) :
    valid j H w x ↔ ((flatten j x).map (header H w)).Nodup ∧
      ∀ r ∈ flatten j x, r.1 = true → reverse H w r ∈ flatten j x := by
  constructor
  · exact fun h => ⟨h.1, fun _ hr _ => h.2.subset (List.mem_map_of_mem hr)⟩
  · rintro ⟨hn, hm⟩
    refine ⟨hn, ?_⟩
    have hd := (hn.of_map (header H w)).map (reverse_involutive H w).injective
    apply (hd.subperm ?_).perm_of_length_le (by simp)
    rintro _ h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    cases ha : r.1
    · have he : reverse H w r = r := by
        unfold reverse
        rw [ite_eq_right (by simp [ha])]
      rw [he]
      exact hr
    · exact hm r hr ha

variable (F : Type) [Field F]

private theorem id_net (H w : ℕ) :
    DNet F (word (H + w)) (word H) (identifier H w) (H + w) := by
  induction w with
  | zero => exact (DNet.id F (word H)).mono (by simp)
  | succ w ih =>
    have t := ((DNet.discard F .bit).par ih).post ((Rewire.swap _ _).comp (.unit _))
    exact t.mono (by simp [wd]; omega)

private theorem header_net (H w : ℕ) :
    DNet F (row H w) (word (H + 2)) (header H w) (H + w + 2) := by
  have bit := DNet.id F .bit
  exact (bit.par (bit.par (id_net F H w))).mono (by simp [wd]; omega)

theorem reverse_net (H w : ℕ) : DNet F (row H w) (row H w) (reverse H w) (H + w + 6) := by
  have gate := DNet.table F (.pair .bit .bit) .bit
    (fun x => if x.1 then !x.2 else x.2) (by decide)
  have t := ((DNet.fst F .bit .bit).pair gate).par (DNet.id F (word (H + w)))
  exact ((t.pre (.assoc' _ _ _)).post (.assoc _ _ _)).mono (by simp [wd]; omega)

open Classical in
theorem net {F : Type} [Field F] {j H w m : ℕ} (ht : Radix.Tag F j (H + w + 2) m) :
    ∃ v ≤ m + 10000 * 2 ^ j * (w + (1 + H) * (j + 1) ^ 2),
      Net F (tree j (word (H + w + 2))) .unit (fun x _ => if valid j H w x then 1 else 0) v := by
  let t := tree j (row H w)
  have heads := (Tagged.mapRows_net (header_net F H w) j).comp (nodup_net F j (H + 2))
  have pair := (DNet.id F t).pair (Tagged.mapRows_net (reverse_net F H w) j)
  obtain ⟨r, hr, prep⟩ := pair.pair heads
  obtain ⟨k, v, hk, hv, hcheck⟩ := Install.blind ht
  have pin := Net.table (F := F) .bit .unit (fun b _ => if b then 1 else 0) (by decide)
  have h := prep.comp (((Install.uncurry hk).par pin).post (.unit' _))
  refine ⟨r + (v + wd t + 1), ?_, ?_⟩
  · have := Nat.two_pow_pos j
    simp only [t, row, wd_tree] at hr ⊢
    rw [wd_word] at hr ⊢
    ring_nf at hr hv ⊢
    omega
  · convert h using 1
    funext x _
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      decide_eq_true_eq, Tagged.flatten_mapRows]
    by_cases hn : ((flatten j x).map (header H w)).Nodup
    · rw [hcheck _ _ (hn.of_map _)]
      simp [valid, Tagged.permuted, Tagged.flatten_mapRows, hn]
    · simp [valid, hn]

end Unification.OmegaNetworks.Transcript.Messages
end

section
/-!
# Equality links implemented by packets

Select the headers and their pairing before reading payloads. Once
those headers are checked, the global permutation test imposes exactly
the indicated bit equalities between opposite ends of each active key.
-/

namespace Unification.OmegaNetworks.Transcript.Messages

def appendWord (H : ℕ) : (w : ℕ) → Val (word w) → Val (word H) → Val (word (H + w))
  | 0, _, a => a
  | w + 1, x, a => (x.1, appendWord H w x.2 a)

def assemble {H w : ℕ} (a : Val (word (H + 2))) (v : Val (word w)) : Val (row H w) :=
  (a.1, a.2.1, appendWord H w v a.2.2)

def opposite {H : ℕ} (a : Val (word (H + 2))) : Val (word (H + 2)) :=
  (a.1, if a.1 then !a.2.1 else a.2.1, a.2.2)

theorem header_assemble {H w : ℕ} (a : Val (word (H + 2))) (v : Val (word w)) :
    header H w (assemble a v) = a := by
  suffices identifier H w (appendWord H w v a.2.2) = a.2.2 by
    exact Prod.ext rfl (Prod.ext rfl this)
  induction w with
  | zero => rfl
  | succ w ih => exact ih v.2

theorem reverse_assemble {H w : ℕ} (a : Val (word (H + 2))) (v : Val (word w)) :
    reverse H w (assemble a v) = assemble (opposite a) v := rfl

theorem assemble_injective {H w : ℕ} (a : Val (word (H + 2))) :
    Function.Injective (assemble (w := w) a) := by
  suffices Function.Injective (fun x => appendWord H w x a.2.2) from
    fun _ _ h => this (congrArg (fun k => k.2.2) h)
  induction w with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ w ih =>
    intro x y h
    change (x.1, appendWord H w x.2 a.2.2) = (y.1, appendWord H w y.2 a.2.2) at h
    exact Prod.ext (Prod.mk.inj h).1 (ih (Prod.mk.inj h).2)

structure Delivery (j H : ℕ) where
  head : Fin (2 ^ j) → Val (word (H + 2))
  unique : Function.Injective head
  peer : Fin (2 ^ j) → Fin (2 ^ j)
  pairs : ∀ i, (head i).1 = true → head (peer i) = opposite (head i)

namespace Delivery
variable {j H w : ℕ} (p : Delivery j H)

theorem valid_iff {m : Val (tree j (row H w))} (v : Fin (2 ^ j) → Val (word w))
    (hm : flatten j m = List.ofFn (fun i => assemble (p.head i) (v i))) :
    valid j H w m ↔ ∀ i, (p.head i).1 = true → v (p.peer i) = v i := by
  rw [Messages.valid_iff, hm, List.map_ofFn]
  have hu : (List.ofFn (header H w ∘ fun i => assemble (p.head i) (v i))).Nodup := by
    rw [show (header H w ∘ fun i => assemble (p.head i) (v i)) = p.head from
      funext fun i => header_assemble _ _]
    exact List.nodup_ofFn.mpr p.unique
  refine ⟨?_, fun h => ⟨hu, ?_⟩⟩
  · intro h i hi
    have he := h.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) hi
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
    rw [reverse_assemble, ← p.pairs _ hi] at hk
    have h' := congrArg (header H w) hk
    simp only [header_assemble] at h'
    have := p.unique h'
    subst k
    exact assemble_injective _ hk
  · intro r hr hi
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact List.mem_ofFn.mpr ⟨p.peer i, by rw [p.pairs i hi, h i hi, reverse_assemble]⟩

variable {A : Type} (tap : Fin (2 ^ j) → slots (word w) → A)

def link (a b : A) : Prop :=
  ∃ i k, (p.head i).1 = true ∧ tap (p.peer i) k = a ∧ tap i k = b

theorem checks {m : Val (tree j (row H w))} (z : A → Bool)
    (hm : flatten j m = List.ofFn (fun i =>
      assemble (p.head i) ((bits (word w)).symm (z ∘ tap i)))) :
    valid j H w m ↔ ∀ a b, p.link tap a b → z a = z b := by
  rw [p.valid_iff _ hm]
  constructor
  · rintro h _ _ ⟨i, k, hi, rfl, rfl⟩
    exact congrFun ((bits (word w)).symm.injective (h i hi)) k
  · intro h i hi
    exact congrArg (bits (word w)).symm (funext fun k => h _ _ ⟨i, k, hi, rfl, rfl⟩)

end Delivery
end Unification.OmegaNetworks.Transcript.Messages
end
