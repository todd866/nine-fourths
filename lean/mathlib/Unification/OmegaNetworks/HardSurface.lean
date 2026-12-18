-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardPieces
import Unification.OmegaNetworks.HardRecovery
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Products with one shared rational parameter

Principal parts and constant terms suffice to reconstruct the whole
product. The convolution uses only nonpositive total series orders,
even though an individual factor may contribute a regular term.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Motion

open Polynomial Finset
open scoped Classical
variable {K ι D : Type*} [Field K]

private theorem regular_prod (s : Finset ι) (z : K) (a b : ι → K[X])
    (hb : ∀ i ∈ s, (b i).eval z ≠ 0) :
    regular z (∏ i ∈ s, a i) (∏ i ∈ s, b i) = ∏ i ∈ s, regular z (a i) (b i) := by
  have ht (f : ι → K[X]) : (taylor z (∏ i ∈ s, f i) : PowerSeries K) =
      ∏ i ∈ s, (taylor z (f i) : PowerSeries K) := by
    clear hb
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp only [prod_insert hi, taylor_mul, Polynomial.coe_mul, ih]
  have he : (∏ i ∈ s, b i).eval z ≠ 0 := by rw [eval_prod]; exact prod_ne_zero_iff.mpr hb
  have hn : (taylor z (∏ i ∈ s, b i) : PowerSeries K) ≠ 0 := by
    intro h
    apply he
    simpa only [constantCoeff_coe, taylor_coeff_zero, map_zero] using congrArg PowerSeries.constantCoeff h
  apply mul_right_cancel₀ hn
  rw [regular_mul _ _ _ he, ht, ht, ← prod_mul_distrib]
  exact prod_congr rfl fun i hi => (regular_mul _ _ _ (hb i hi)).symm

variable [Fintype ι]

private theorem prod_poles (s : Finset K) (d : ι → ℕ) :
    ∏ i, poles s (fun _ => d i) = poles s (fun _ => ∑ i, d i) := by
  unfold poles
  rw [prod_comm]
  simp only [prod_pow_eq_pow_sum]

/-- An entrywise statement for a subspace of tables. The summation
indices in the hypothesis are series orders shifted by the pole bounds. -/
theorem product_mem (W : Submodule K (D → K)) (s : Finset K) (hs : s.Nonempty)
    (a : ι → D → K[X]) (d : ι → ℕ) (hd : ∀ i y, (a i y).natDegree ≤ s.card * d i)
    (h : ∀ z ∈ s, ∀ u : ι → ℕ, (∑ i, u i) ≤ ∑ i, d i →
      (fun y => ∏ i, jet z (poles (s.erase z) (fun _ => d i)) (u i) (a i y)) ∈ W) (x : K) :
    (fun y => ∏ i, (a i y).eval x / (poles s (fun _ => d i)).eval x) ∈ W := by
  let H := ∑ i, d i
  let q := poles s (fun _ => H)
  let u (z : K) := poles (s.erase z) (fun _ => H)
  let P (y : D) := ∏ i, a i y
  have deg (y : D) : (P y).natDegree ≤ s.card * H := calc
    _ ≤ ∑ i, (a i y).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i, s.card * d i := sum_le_sum fun i _ => hd i y
    _ = _ := (mul_sum _ _ _).symm
  have size : s.card * H < ∑ _ ∈ s, (H + 1) := by
    simpa using Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self H) hs.card_pos
  obtain ⟨c, hc⟩ := reconstruct_jets s (fun _ => H + 1) u (fun z _ => poles_eval _ (notMem_erase z s))
    _ size (jet x q 0)
  have he : (fun y => ∏ i, (a i y).eval x / (poles s (fun _ => d i)).eval x) =
      ∑ v, c v • (fun y => jet v.1.val (u v.1.val) v.2.val (P y)) := by
    funext y
    rw [prod_div_distrib, ← eval_prod, ← eval_prod, prod_poles, ← jet_zero, hc _ (deg y)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  refine W.sum_mem (fun v _ => W.smul_mem _ ?_)
  let z := v.1.val
  let n := v.2.val
  have eqn : (fun y => jet z (u z) n (P y)) =
      ∑ l ∈ finsuppAntidiag univ n,
        (fun y => ∏ i, jet z (poles (s.erase z) (fun _ => d i)) (l i) (a i y)) := by
    funext y
    rw [Finset.sum_apply]
    change PowerSeries.coeff n (regular z _ _) = _
    unfold u H P
    rw [← prod_poles, regular_prod _ _ _ _ (fun i _ => poles_eval _ (notMem_erase z s)),
      PowerSeries.coeff_prod]
    rfl
  rw [eqn]
  exact W.sum_mem fun l hl => h z v.1.property l (by
    rw [(mem_finsuppAntidiag.mp hl).1]; exact Nat.lt_succ_iff.mp v.2.isLt)

end Unification.OmegaNetworks.Sphere.Motion
end

/-! # Products of arrays and bounds after closing an auxiliary leg -/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S] [Nonempty S] {n : ℕ}

theorem product_tables (X : Fin n → S → Type) [∀ i s, Fintype (X i s)]
    (V : ∀ i, (∀ s, X i s) → K) :
    (∏ i, ofRaw (Raw.ofTable (X i) (V i))) = ofRaw (Raw.ofTable (fun s => ∀ i, X i s)
      (fun x => ∏ i, V i (fun s => x s i))) := by
  classical
  induction n with
  | zero =>
    rw [Finset.prod_of_isEmpty]
    apply ofRaw_eq
    refine Raw.equiv_coeff (fun s => Equiv.ofUnique Unit (∀ i, X i s)) fun x => ?_
    erw [Raw.coeff_ofTable]
    change (∑ _ : Unit, ∏ _ : S, (1 : K)) = _
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun i => X i.succ), ← ofRaw_mul]
    apply ofRaw_eq
    refine Raw.equiv_coeff (fun s => Fin.consEquiv (fun i => X i s)) fun x => ?_
    rw [Raw.coeff_mul]
    erw [Raw.coeff_ofTable, Raw.coeff_ofTable, Raw.coeff_ofTable]
    change (∀ s, X 0 s × (∀ i : Fin n, X i.succ s)) at x
    change _ = ∏ i, V i (fun s => Fin.cons (α := fun k => X k s) (x s).1 (x s).2 i)
    simp only [Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]

variable {I : Type} [Fintype I]

theorem product_span_le (X : Fin n → S → Type) [∀ i s, Fintype (X i s)]
    (V : ∀ i, (∀ s, X i s) → K) (L : I → ∀ i, (∀ s, X i s) → K)
    (c : I → K) (h : ∀ x : ∀ i s, X i s, (∏ i, V i (x i)) = ∑ j, c j * ∏ i, L j i (x i)) :
    ∏ i, ofRaw (Raw.ofTable (X i) (V i)) ≤ ∑ j, ∏ i, ofRaw (Raw.ofTable (X i) (L j i)) := by
  simp_rw [product_tables]
  exact span_le _ _ _ c (fun x => h (fun i s => x s i))

variable [DecidableEq S]

/-- The auxiliary site can be placed at a different old site in each
summand without increasing the cost of any closed restriction. -/
theorem padded_sum_le (P : I → Tensor K (S ⊕ Unit)) (loc : I → S) (T : Tensor K S)
    (h : pad Unit T ≤ ∑ j, P j) :
    T ≤ ∑ j, place (Sum.elim id (fun _ => loc j)) (P j) := by
  classical
  suffices ∀ s : Finset I, ∀ T : Tensor K S, pad Unit T ≤ ∑ j ∈ s, P j →
      T ≤ ∑ j ∈ s, place (Sum.elim id (fun _ => loc j)) (P j) from this _ _ h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro U hU
    rw [Finset.sum_empty, ← (padding Unit).zero] at hU
    rw [Finset.sum_empty]
    exact ((padding Unit).le_iff _ _).mp hU
  | insert j s hj ih =>
    intro U hU
    rw [Finset.sum_insert hj] at hU ⊢
    obtain ⟨A, B, hA, hB, hAB⟩ := (padding Unit).split hU

    let g : S ⊕ Unit → S := Sum.elim id (fun _ => loc j)
    have ht := place_mono g hA
    rw [← place_inl, ← place_comp, show g ∘ Sum.inl = id from rfl, place_id] at ht
    refine hAB.trans ((add_le_add_right A _ B ht).trans ?_)
    have h := add_le_add_right _ _ (place g (P j)) (ih B hB)
    rw [add_comm B, add_comm _ (place g (P j))] at h
    exact h

end Unification.OmegaNetworks.Spectral.Tensor
end

/-!
# Printing one station from its intrinsic star

Each internal bundle has a short name shared by its two ends. Split
it into equal units, preserving the order of the bits. Two additional
spans contain all exterior bits, one per side of the station.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Coloring Classical Assembly

abbrev Band (A : Type) (c : ℕ) := Bool × Option (A × Fin c)

structure Star (F A : Type) (d : ℕ) where
  ext : Bool → ℕ
  link : Bool → A → Option (B d × ℕ)
  value : List Bool → List Bool → (Bool → A → List Bool) → F

variable {F A : Type} {d c e : ℕ}

namespace Star
variable (S : Star F A d) (ix : Band A c ↪ B e) (u : ℕ)

abbrev Port (d e : ℕ) := ℕ × Bool × Option (B d × B 0 × B e)

def spec (s : Band A c) : Port d e :=
  match s with
  | (b, none) => (S.ext b, b, none)
  | (b, some (i, j)) => match S.link b i with
    | some (q, n) => if j.val < n / u then (u, b, some (q, 0, ix (!b, some (i, j)))) else (0, b, none)
    | none => (0, b, none)

def desc : B e → Port d e := Function.extend ix (S.spec ix u) (fun _ => (0, false, none))

theorem desc_band (s : Band A c) : S.desc ix u (ix s) = S.spec ix u s :=
  ix.injective.extend_apply _ _ _

theorem desc_ext (b : Bool) : S.desc ix u (ix (b, none)) = (S.ext b, b, none) := S.desc_band ix u _

theorem desc_link {b : Bool} {i : A} {q : B d} {n : ℕ}
    (h : S.link b i = some (q, n)) (j : Fin c) (hj : j.val < n / u) :
    S.desc ix u (ix (b, some (i, j))) = (u, b, some (q, 0, ix (!b, some (i, j)))) := by
  rw [desc_band]; simp only [spec, h, ite_eq_left hj]

def body (f : B e → ℕ → Bool) (b : Bool) (l : A) : List Bool :=
  match S.link b l with
  | none => []
  | some (_, n) => List.ofFn fun i : Fin n =>
    if h : i.val / u < c then f (ix (b, some (l, ⟨i.val / u, h⟩))) (i.val % u) else false

def output (f : B e → ℕ → Bool) : F :=
  let ext b := List.ofFn fun i : Fin (S.ext b) => f (ix (b, none)) i
  S.value (ext false) (ext true) (S.body ix u f)

def pattern : Assembly.Pattern F d 0 e where
  width _ s := (S.desc ix u s).1
  direction _ s := (S.desc ix u s).2.1
  peer _ s := (S.desc ix u s).2.2
  value _ t := S.output ix u (fun j k => if h : k < (S.desc ix u j).1 then t j ⟨k, h⟩ else false)

def vacant [One F] : Assembly.Pattern F d 0 e :=
  {width := fun _ _ => 0, direction := fun _ _ => false, peer := fun _ _ => none, value := fun _ _ => 1}

theorem active {i : B e} (h : 0 < (S.desc ix u i).1 ∨ (S.desc ix u i).2.2 ≠ none) :
    (∃ b, i = ix (b, none)) ∨
      ∃ b l j q n, i = ix (b, some (l, j)) ∧ S.link b l = some (q, n) ∧ j.val < n / u := by
  by_cases hi : ∃ s, ix s = i
  swap
  · simp [desc, Function.extend, hi] at h
  obtain ⟨⟨b, _ | ⟨l, j⟩⟩, rfl⟩ := hi
  · exact .inl ⟨b, rfl⟩
  · right
    rw [desc_band] at h
    cases hn : S.link b l with
    | none => simp [spec, hn] at h
    | some p =>
      refine ⟨b, l, j, p.1, p.2, rfl, hn, ?_⟩
      by_contra hg
      simp [spec, hn, hg] at h

end Star
end Unification.OmegaNetworks.Sphere.Print
end

/-! Construct a seating by assigning addresses to global wire ends. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Assembly Classical

variable {F : Type} [Field F] {a b : Wire}
  (S : Scheme F) (r : S.format.obj) (G : Diagram F a b)

structure Seating where
  vertex : G.V ↪ S.Vtx
  ends : G.End ≃ S.Pin r
  station : ∀ p, (ends p).1.1 = vertex (G.station p)
  value : ∀ (t : S.Pin r → Bool) (v : G.V),
    S.table r (vertex v) (t ∘ S.port r (vertex v)) =
      G.weight v (t ∘ ends ∘ .inl) (t ∘ ends ∘ .inr)
  empty : ∀ v ∉ Set.range vertex, ∀ t, S.table r v t = 1

namespace Seating
variable {S r G} (H : Seating S r G) (v : G.V)

omit [Field F] in
private theorem port_injective (u : S.Vtx) : Function.Injective (S.port r u) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  have hs : s = t := congrArg (fun p => p.1.2) h
  subst t
  have : i = j := Fin.ext (congrArg (fun p => p.2.val) h)
  rw [this]

private def localSlots : S.LocalPin r (H.vertex v) ≃ {i : S.Pin r // i.1.1 = H.vertex v} :=
  Equiv.ofBijective (fun i => ⟨S.port r (H.vertex v) i, rfl⟩)
    ⟨fun _ _ h => port_injective _ (congrArg Subtype.val h), by
      rintro ⟨⟨⟨u, j⟩, l⟩, he⟩
      change u = H.vertex v at he
      subst u
      exact ⟨⟨j, l⟩, rfl⟩⟩

def pin : G.Port v ≃ S.LocalPin r (H.vertex v) :=
  (G.incident v).trans <| (H.ends.subtypeEquiv (fun _ => by
    rw [H.station, H.vertex.injective.eq_iff])).trans (H.localSlots v).symm

theorem pin_eq (i : G.Port v) :
    S.port r (H.vertex v) (H.pin v i) = H.ends (G.portEquiv ⟨v, i⟩) :=
  congrArg Subtype.val ((H.localSlots v).apply_symm_apply _)

def seat : S.Seating r G where
  vertex := H.vertex
  pin := H.pin
  cover j := by
    obtain ⟨t, rfl⟩ := H.ends.surjective j
    exact ⟨_, (H.station t).symm⟩
  vacant := H.empty
  sample v t := by
    let f := Function.extend (S.port r (H.vertex v)) t (fun _ => false)
    have hf : f ∘ S.port r (H.vertex v) = t :=
      funext fun i => (port_injective (S := S) (r := r) (H.vertex v)).extend_apply t (fun _ => false) i
    have h := H.value f v
    rw [hf] at h
    rw [h]
    change Transcript.sample (G.table v) (fun i => f (H.ends (G.portEquiv ⟨v, i⟩))) = _
    congr 1
    funext i
    rw [← H.pin_eq]
    exact congrFun hf _

theorem ends_eq : H.seat.ends = H.ends := by
  apply Equiv.ext
  intro t
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective t
  exact (H.seat.ends_at v i).trans (H.pin_eq v i)

end Seating
end Unification.OmegaNetworks.Sphere.Print
end

/-! # Terms in the shared-parameter expansion of a product -/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Added

open Sphere

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}

/-- A pole and a list of output energies. Only nonpositive total
series orders are needed. -/
abbrev Choice (e : Fin n → A ⊕ Unit → ℕ) (M : ℕ) :=
  {v : A × (Fin n → Fin (2 * n * M + 1)) //
    (∑ j, (v.2 j).val) ≤ ∑ j, (e j (.inl v.1) + e j (.inr ()))}

/-- Contract the two incident inputs with a fusion map and place its
output at the pole. -/
def term (z : A → F) (e : A ⊕ Unit → ℕ) (i : A) (g : ℕ) (x : States 1 e) : F :=
  ∑ y : Level 1 g, fusion F (x (.inl i)).val.val (x (.inr ())).val.val y.val.val *
    sphereForm z (Function.update (fun j => e (.inl j)) i g)
      (Insertion.changeAt i (fun j => x (.inl j)) y)

end Unification.OmegaNetworks.Routing.Added
end

/-!
# Counting nonpositive-order choices

Weight each output energy geometrically. On the budgeted lists the
product weight is at least one half per factor, while summing over all
energies costs only a linear factor in the average energy budget.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Added

open Finset

variable {A : Type} [Fintype A] {n : ℕ}

private theorem count (q H : ℕ) (ok : A × (Fin n → Fin q) → Prop) [DecidablePred ok]
    (budget : ∀ x, ok x → (∑ j, (x.2 j).val) ≤ H * n) :
    (Fintype.card {x // ok x} : ℝ) ≤ Fintype.card A * (4 * ((H : ℝ) + 1)) ^ n := by
  classical
  let b := 2 * ((H : ℝ) + 1)
  have hb : 2 ≤ b := by dsimp [b]; linarith
  have hb' : 0 < b := by linarith
  let r := 1 - b⁻¹
  have h_inv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hr : 0 ≤ r := sub_nonneg.mpr h_inv
  have hr' : r ≤ 1 := sub_le_self _ (inv_nonneg.mpr hb'.le)
  have small : (1 / 2 : ℝ) ≤ r ^ H := by
    have e := one_add_mul_le_pow (by linarith : -2 ≤ -b⁻¹) H
    have hdiv : (H : ℝ) / b ≤ 1 / 2 := (div_le_iff₀ hb').mpr (by dsimp [b]; linarith)
    rw [div_eq_mul_inv] at hdiv
    change _ ≤ (1 + -b⁻¹) ^ H
    linarith
  have series : (∑ j : Fin q, r ^ j.val) ≤ b := by
    rw [Fin.sum_univ_eq_sum_range]
    have e := geom_sum_mul_neg r q
    have h : 1 - r = b⁻¹ := by unfold r; ring
    rw [h, ← div_eq_mul_inv] at e
    exact (div_le_one hb').mp (by rw [e]; exact sub_le_self _ (pow_nonneg hr _))
  let w (x : A × (Fin n → Fin q)) := r ^ (∑ j, (x.2 j).val)
  have low (x) (hx : ok x) : (1 / 2 : ℝ) ^ n ≤ w x := calc
    _ ≤ (r ^ H) ^ n := pow_le_pow_left₀ (by norm_num) small _
    _ ≤ w x := by rw [← pow_mul]; exact pow_le_pow_of_le_one hr hr' (budget x hx)
  have high : (∑ x, w x) ≤ (Fintype.card A : ℝ) * b ^ n := by
    simp only [Fintype.sum_prod_type, w, ← prod_pow_eq_pow_sum]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin q) => r ^ i.val)]
    simp only [sum_const, prod_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hr _) series _) (Nat.cast_nonneg _)
  let S := univ.filter ok
  have h : (Fintype.card {x // ok x} : ℝ) * (1 / 2 : ℝ) ^ n ≤ (Fintype.card A : ℝ) * b ^ n := calc
    _ = ∑ _ ∈ S, (1 / 2 : ℝ) ^ n := by simp [S, Fintype.card_subtype]
    _ ≤ ∑ x ∈ S, w x := sum_le_sum fun x hx => low x (mem_filter.mp hx).2
    _ ≤ ∑ x, w x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pow_nonneg hr _
    _ ≤ _ := high
  calc
    _ ≤ ((Fintype.card A : ℝ) * b ^ n) / (1 / 2 : ℝ) ^ n := (le_div_iff₀ (by positivity)).mpr h
    _ = _ := by rw [mul_div_assoc, ← div_pow]; congr 2; unfold b; ring

theorem card_choice (e : Fin n → A ⊕ Unit → ℕ) (M : ℕ) (hn : 0 < n) (he : ∀ j i, e j i ≤ M) :
    (Fintype.card (Choice e M) : ℝ) ≤ (((M : ℝ) + 2) ^ (Fintype.card A + 8)) ^ n := by
  have h : (Fintype.card (Choice e M) : ℝ) ≤ Fintype.card A * (4 * ((2 * M : ℕ) + 1 : ℝ)) ^ n := by
    apply count
    intro x hx
    apply hx.trans
    calc
      _ ≤ ∑ _ : Fin n, 2 * M := sum_le_sum fun j _ => by
        have h₁ := he j (.inl x.1)
        have h₂ := he j (.inr ())
        omega
      _ = _ := by simp [mul_comm]
  let t := (M : ℝ) + 2
  have ht : 2 ≤ t := by unfold t; linarith
  have ht' : 1 ≤ t := by linarith
  have h₁ : (Fintype.card A : ℝ) ≤ t ^ Fintype.card A :=
    le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card A)).le)
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht _)
  have h₂ : 4 * ((2 * M : ℕ) + 1 : ℝ) ≤ t ^ 8 := calc
    _ ≤ t * 2 ^ 7 := by dsimp [t]; push_cast; linarith
    _ ≤ t * t ^ 7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht _) (by linarith)
    _ = _ := by ring
  rw [pow_add, mul_pow]
  refine h.trans (mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity))
  exact h₁.trans (le_self_pow₀ (one_le_pow₀ ht') hn.ne')

variable [DecidableEq A] {e : Fin n → A ⊕ Unit → ℕ} {M : ℕ}

def reassigned (v : Choice e M) (j : Fin n) : A → ℕ :=
  Function.update (fun i => e j (.inl i)) v.val.1 (v.val.2 j).val

/-- A common collision site allows the energy of one factor to pay for
another, even with different penalties at the different sites. -/
theorem penalty (B : ℝ) (t : A ⊕ Unit → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ t (.inr ())) (v : Choice e M) :
    (∑ j, (B + ∑ i, t (.inl i) * (reassigned v j i : ℝ))) ≤
      ∑ j, (B + ∑ i, t i * (e j i : ℝ)) := by
  let a := v.val.1
  let rest j := B + ∑ i ∈ univ.erase a, t (.inl i) * (e j (.inl i) : ℝ)
  have left (j : Fin n) : B + ∑ i, t (.inl i) * (reassigned v j i : ℝ) =
      rest j + t (.inl a) * (v.val.2 j).val := by
    rw [← sum_erase_add _ _ (mem_univ a), ← add_assoc]
    have h : reassigned v j a = (v.val.2 j).val := Function.update_self _ _ _
    rw [h]
    congr 2
    apply sum_congr rfl
    intro i hi
    rw [reassigned, Function.update_of_ne (mem_erase.mp hi).1]
  have right (j : Fin n) :
      rest j + t (.inl a) * ((e j (.inl a) + e j (.inr ()) : ℕ) : ℝ) ≤
        B + ∑ i, t i * (e j i : ℝ) := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), ← sum_erase_add _ _ (mem_univ a)]
    unfold rest
    have h := mul_le_mul_of_nonneg_right (ht (.inl a)).2 (Nat.cast_nonneg (α := ℝ) (e j (.inr ())))
    push_cast
    linarith
  simp_rw [left]
  refine le_trans ?_ (sum_le_sum (fun j _ => right j))
  simp only [sum_add_distrib, ← mul_sum, ← Nat.cast_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by simpa only [sum_add_distrib] using v.property)) (ht _).1)

end Unification.OmegaNetworks.Routing.Added
end

/-! # Locating a fusion map at the site of the collision -/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Added

open Finset Sphere Spectral

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

/-- A sum ranging over one site's internal states is a local restriction
when the other sites' input coordinates are independent of that state. -/
private theorem local_sum {I : Type} [Fintype I] (U V : Raw F A) (i : A)
    (c : V.leg i → I → F) (f : ∀ j, V.leg j → I → U.leg j)
    (hi : ∀ j ≠ i, ∀ x a b, f j x a = f j x b)
    (he : ∀ x, V.coeff x = ∑ a, c (x i) a * U.coeff (fun j => f j (x j) a)) :
    U.Restricts V := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h =>
    exact (Raw.Restricts.zero U).trans ((Raw.zero_restricts_iff _).mpr (by simp [he]))
  | inr h =>
    let b := Classical.arbitrary I
    let L (j : A) : V.leg j → U.leg j → F :=
      Function.update (fun j x y => if y = f j x b then (1 : F) else 0) i
        (fun x y => ∑ a, if y = f i x a then c x a else 0) j
    refine ⟨L, fun x => ?_⟩
    have cent (t : U.term) :
        (∑ y, L i (x i) y * U.factor t i y) = ∑ a, c (x i) a * U.factor t i (f i (x i) a) := by
      simp only [L, Function.update_self, sum_mul]
      rw [sum_comm]
      simp [ite_mul]
    have tail (t : U.term) (a : I) :
        (∏ j ∈ univ.erase i, ∑ y, L j (x j) y * U.factor t j y) =
          ∏ j ∈ univ.erase i, U.factor t j (f j (x j) a) := by
      apply prod_congr rfl
      intro j hj
      have hn := (mem_erase.mp hj).1
      simp [L, hn, ite_mul, hi j hn (x j) b a]
    rw [he]
    simp only [Raw.coeff, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [← mul_prod_erase _ _ (mem_univ i), cent, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [tail t a, ← mul_prod_erase _ _ (mem_univ i), mul_assoc]

theorem place_term (z : A → F) (e : A ⊕ Unit → ℕ) (i : A) (g : ℕ) :
    Tensor.place (Sum.elim id (fun _ => i))
        (Tensor.ofRaw (Raw.ofTable (fun j => Level 1 (e j)) (term z e i g))) ≤
      sphereTensor z (Function.update (fun j => e (.inl j)) i g) := by
  classical
  let loc : A ⊕ Unit → A := Sum.elim id (fun _ => i)
  let e' := Function.update (fun j => e (.inl j)) i g
  let U := Raw.ofTable (fun j => Level 1 (e' j)) (sphereForm z e')
  let V := (Raw.ofTable (fun j => Level 1 (e j)) (term z e i g)).group loc
  let fromOld (j : A) (x : V.leg j) : Level 1 (e (.inl j)) := x ⟨.inl j, rfl⟩
  let fromNew (x : V.leg i) : Level 1 (e (.inr ())) := x ⟨.inr (), rfl⟩
  let c (x : V.leg i) (w : Level 1 g) :=
    fusion F (fromOld i x).val.val (fromNew x).val.val w.val.val
  let f (j : A) (x : V.leg j) (w : Level 1 g) : Level 1 (e' j) :=
    ⟨if j = i then w.val else (fromOld j x).val, by
      by_cases h : j = i
      · subst j; simpa [e'] using w.2
      · simpa [h, e'] using (fromOld j x).2⟩
  change U.Restricts V
  apply local_sum U V i c f
  · intro j hj x a b
    exact Subtype.ext (by simp [f, hj])
  · intro x
    unfold V U
    erw [Raw.coeff_group, Raw.coeff_ofTable]
    unfold term
    apply sum_congr rfl
    intro y _
    erw [Raw.coeff_ofTable]
    congr 2
    funext j
    exact Subtype.ext (Insertion.changeAt_val i (fun l => fromOld l (x l)) y j)

end Unification.OmegaNetworks.Routing.Added
end

/-!
# Principal parts of a product of sphere forms

All factors use one moving position. Nonpositive total series order
at one pole implies an additive bound on the sum of fused energies.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Added

open Finset Polynomial Sphere Sphere.Motion
open scoped Classical
variable {F A : Type} [Field F] [Fintype A] [DecidableEq A]

private def word (z : A → F) (i : A) {e : A ⊕ Unit → ℕ} (x : States 1 e) :=
  triple (Insertion.mark z i) (x (.inl i)).val.val (x (.inr ())).val.val
    (Insertion.rest z i (fun j => x (.inl j)))

private def bound (e : A ⊕ Unit → ℕ) := ((∑ i, e (.inl i)) + e (.inr ())) / 2

omit [Field F] in
private theorem weight_word (z : A → F) (i : A) {e : A ⊕ Unit → ℕ} (x : States 1 e) :
    weight (word z i x) / 2 = bound e := by
  rw [word, weight_triple, (x (.inl i)).property, (x (.inr ())).property, Insertion.weight_rest]
  unfold bound
  have := Finset.sum_erase_add univ (fun j => e (.inl j)) (mem_univ i)
  omega

private theorem value_word (z : A → F) (i : A) (e : A ⊕ Unit → ℕ) :
    ∃ c : F, ∀ s x, sphereForm (Sum.elim z (fun _ => s)) e x =
      c * wick fieldKernel ((word z i x).map (atPoint s)) := by
  obtain ⟨b, m, rfl⟩ : ∃ b m, e = Insertion.energy b m := by
    refine ⟨fun i => e (.inl i), e (.inr ()), funext ?_⟩
    rintro (j|⟨⟩) <;> rfl
  obtain ⟨c, _, hc⟩ := Insertion.order_added z i b m
  refine ⟨c, fun s x => ?_⟩
  have he : Insertion.add (e := b) (g := m) (fun j => x (.inl j)) (x (.inr ())) = x := by
    funext j
    rcases j with j|⟨⟩ <;> rfl
  have h := hc s (fun j => x (.inl j)) (x (.inr ()))
  rw [he] at h
  exact h

private def level (e : A ⊕ Unit → ℕ) (i : A) (u : ℕ) : ℤ :=
  e (.inl i) + e (.inr ()) + 2 * ((u : ℤ) - bound e)

private theorem jet_term (z : A → F) (hz : Function.Injective z) (i : A)
    (e : A ⊕ Unit → ℕ) (u : ℕ) :
    let g := level e i u
    let Z := Insertion.marks z
    ∃ c : F, ∀ x : States 1 e,
      jet (z i) (poles (Z.erase (z i)) (fun _ => bound e)) u (numerator Z (word z i x)) =
        if g < 0 then 0 else c * term z e i g.toNat x := by
  intro g Z
  obtain ⟨c, hc, hf⟩ := Insertion.order_base z i (Function.update (fun j => e (.inl j)) i g.toNat)
  refine ⟨c⁻¹, fun x => ?_⟩
  have h := coeff_fusion (Insertion.mark z i) (x (.inl i)).val.val (x (.inr ())).val.val
    (Insertion.rest z i (fun j => x (.inl j))) (Insertion.rest_avoids z hz i _) ((u : ℤ) - bound e)
  dsimp only at h
  rw [(x (.inl i)).property, (x (.inr ())).property] at h
  change (laurent (z i) (numerator Z (word z i x)) (denominatorPoly Z (word z i x))).coeff _ =
    if g < 0 then 0 else _ at h
  rw [denominatorPoly, weight_word, poles_split _ (show z i ∈ Z from (Insertion.mark z i).property),
    coeff_laurent _ _ _ _ (poles_eval _ (notMem_erase _ _))] at h
  rw [h]
  split_ifs
  · rfl
  unfold term
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  erw [hf, Insertion.changeAt_val, ite_eq_left rfl, Insertion.rest_changeAt]
  unfold outcome
  rw [mul_left_comm, ← mul_assoc c⁻¹, inv_mul_cancel₀ hc, one_mul]
  rfl

variable {n : ℕ}

omit [DecidableEq A] in
private theorem choose_levels (e : Fin n → A ⊕ Unit → ℕ) (M : ℕ) (he : ∀ j i, e j i ≤ M)
    (i : A) (v : Fin n → ℕ) (hv : (∑ j, v j) ≤ ∑ j, bound (e j))
    (h : ∀ j, 0 ≤ level (e j) i (v j)) :
    ∃ y : Choice e M, y.val.1 = i ∧ ∀ j, (y.val.2 j).val = (level (e j) i (v j)).toNat := by
  let g j := (level (e j) i (v j)).toNat
  let k j := e j (.inl i) + e j (.inr ())
  have eqn (j) : (g j : ℤ) = k j + 2 * ((v j : ℤ) - bound (e j)) := by
    dsimp only [g]
    rw [Int.toNat_of_nonneg (h j)]
    simp only [k, level, Nat.cast_add]
  have lim : (∑ j, g j) ≤ ∑ j, k j := by
    have hh : (∑ j, (g j : ℤ)) ≤ ∑ j, (k j : ℤ) := by
      simp only [eqn, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← Nat.cast_sum]
      omega
    exact_mod_cast hh
  have total : (∑ j, k j) ≤ 2 * n * M := calc
    _ ≤ ∑ _ : Fin n, (M + M) := sum_le_sum fun j _ => Nat.add_le_add (he j _) (he j _)
    _ = _ := by simp; ring
  have each (j) : g j ≤ 2 * n * M :=
    (single_le_sum (fun i _ => Nat.zero_le (g i)) (mem_univ j)).trans (lim.trans total)
  exact ⟨⟨(i, fun j => ⟨g j, Nat.lt_succ_of_le (each j)⟩), lim⟩, rfl, fun _ => rfl⟩

/-- Expand a product at one common moving position, with coefficients
independent of all basis states. -/
theorem principal [Nonempty A] (z : A → F) (hz : Function.Injective z) (s : F) (hs : s ∉ Set.range z)
    (e : Fin n → A ⊕ Unit → ℕ) (M : ℕ) (he : ∀ j i, e j i ≤ M) :
    ∃ coeff : Choice e M → F, ∀ x : (j : Fin n) → States 1 (e j),
      (∏ j, sphereForm (Sum.elim z (fun _ => s)) (e j) (x j)) =
        ∑ v, coeff v * ∏ j, term z (e j) v.val.1 (v.val.2 j).val (x j) := by
  let Z := Insertion.marks z
  have hs' : s ∉ Z := by simpa [Z, Insertion.marks, Set.mem_range] using hs
  let i₀ : A := Classical.arbitrary A
  choose P hP using fun j => Insertion.order_polynomial z (e j)
  choose t ht hp using hP
  have pn (j i x) : P j x = C (t j i) * numerator Z (word z i x) := hp j i x
  let X := (j : Fin n) → States 1 (e j)
  let val (v : Choice e M) (x : X) := ∏ j, term z (e j) v.val.1 (v.val.2 j).val (x j)
  let W := Submodule.span F (Set.range val)
  have mem : (fun x : X => ∏ j, (P j (x j)).eval s / (poles Z (fun _ => bound (e j))).eval s) ∈ W := by
    apply product_mem W Z ⟨_, (Insertion.mark z i₀).property⟩
    · intro j x
      rw [pn j i₀, natDegree_C_mul (ht j i₀)]
      rw [← weight_word z i₀ (x j)]
      simpa [denominatorPoly, degree_poles] using degree_numerator Z (word z i₀ (x j))
    intro y hy u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    choose b hb using fun j => jet_term z hz i (e j) (u j)
    let Q j := poles (Z.erase (z i)) (fun _ => bound (e j))
    have key (j) (x : X) : jet (z i) (Q j) (u j) (P j (x j)) =
        if level (e j) i (u j) < 0 then 0
        else t j i * b j * term z (e j) i (level (e j) i (u j)).toNat (x j) := by
      rw [pn j i, ← Polynomial.smul_eq_C_mul, map_smul, hb j (x j)]
      simp only [smul_eq_mul, mul_ite, mul_zero, mul_assoc]
    change (fun x : X => ∏ j, jet (z i) (Q j) (u j) (P j (x j))) ∈ W
    by_cases pos : ∀ j, 0 ≤ level (e j) i (u j)
    · obtain ⟨v, hv, hv'⟩ := choose_levels e M he i u hu pos
      have hval : val v ∈ W := Submodule.subset_span ⟨v, rfl⟩
      convert W.smul_mem (∏ j, t j i * b j) hval using 1
      funext x
      simp only [key, not_lt.mpr (pos _), ite_false, Pi.smul_apply, smul_eq_mul, val, hv, hv',
        prod_mul_distrib]
    · push Not at pos
      obtain ⟨j, hj⟩ := pos
      convert W.zero_mem using 1
      funext x
      exact prod_eq_zero (mem_univ j) (by rw [key, ite_eq_left hj])
  choose c hc using fun j => value_word z i₀ (e j)
  have target : (fun x : X => ∏ j, sphereForm (Sum.elim z (fun _ => s)) (e j) (x j)) ∈ W := by
    convert W.smul_mem (∏ j, c j / t j i₀) mem using 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [hc j s (x j), ← eval_sphere Z _ s hs', pn j i₀, eval_mul, eval_C, denominatorPoly, weight_word]
    rw [mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (ht j i₀)]
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp target
  refine ⟨k, fun x => ?_⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, val] using (congrFun hk x).symm

end Unification.OmegaNetworks.Routing.Added
end

/-!
# Closing a product of spheres at a shared insertion

Expand the product in nonpositive series orders at one of the original
marks. For each term, any closed restriction costs at most the product
with updated energies at that single site. The number of terms costs
only a polynomial factor per sphere.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Sphere Spectral Finset

namespace Added

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}

private theorem price_product (f : Tensor F A →+* ℝ) (hf : Monotone f) (z : A → F)
    (B : ℝ) (t : A ⊕ Unit → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ t (.inr ()))
    (hbase : ∀ e, f (sphereTensor z e) ≤ Real.exp (B + ∑ i, t (.inl i) * (e i : ℝ)))
    (s : F) (M : ℕ) (e : Fin n → A ⊕ Unit → ℕ) (hn : 0 < n) (he : ∀ j i, e j i ≤ M)
    (T : Tensor F A)
    (hT : Tensor.pad Unit T ≤ ∏ j, sphereTensor (Sum.elim z (fun _ => s)) (e j))
    (c : Choice e M → F)
    (hc : ∀ x : (j : Fin n) → States 1 (e j),
      (∏ j, sphereForm (Sum.elim z (fun _ => s)) (e j) (x j)) =
        ∑ v, c v * ∏ j, term z (e j) v.val.1 (v.val.2 j).val (x j)) :
    f T ≤ ∏ j, (((M : ℝ) + 2) ^ (Fintype.card A + 8) * Real.exp (B + ∑ i, t i * (e j i : ℝ))) := by
  classical
  let J := Choice e M
  let X (j : Fin n) i := Level 1 (e j i)
  let U (v : J) (j : Fin n) :=
    Tensor.ofRaw (Raw.ofTable (X j) (term z (e j) v.val.1 (v.val.2 j).val))
  let loc (v : J) : A ⊕ Unit → A := Sum.elim id (fun _ => v.val.1)
  have hp : Tensor.pad Unit T ≤ ∑ v, ∏ j, U v j :=
    hT.trans (Tensor.product_span_le X _ _ c hc)
  have bound := Tensor.padded_sum_le (fun v => ∏ j, U v j) (fun v => v.val.1) T hp
  let E := Real.exp (∑ j, (B + ∑ i, t i * (e j i : ℝ)))
  have each (v : J) : f (Tensor.place (loc v) (∏ j, U v j)) ≤ E := by
    have hs : Function.Surjective (loc v) := fun i => ⟨.inl i, rfl⟩
    rw [Tensor.place_eq_group _ hs, map_prod, map_prod]
    calc
      _ ≤ ∏ j, Real.exp (B + ∑ i, t (.inl i) * (reassigned v j i : ℝ)) := by
        apply prod_le_prod₀
        · intro j _
          rw [← map_zero f]
          exact hf (Tensor.zero_le _)
        · intro j _
          rw [← Tensor.place_eq_group]
          exact (hf (place_term z (e j) _ _)).trans (hbase _)
      _ ≤ E := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr (penalty B t ht v)
  calc
    f T ≤ ∑ v, f (Tensor.place (loc v) (∏ j, U v j)) := by rw [← map_sum]; exact hf bound
    _ ≤ (Fintype.card J : ℝ) * E := by
      simpa using sum_le_sum (s := univ) (fun v _ => each v)
    _ ≤ (((M : ℝ) + 2) ^ (Fintype.card A + 8)) ^ n * E :=
      mul_le_mul_of_nonneg_right (card_choice e M hn he) (Real.exp_pos _).le
    _ = _ := by simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, E, Real.exp_sum]

end Added

/-- Joint closure of an arbitrary list of sphere forms at one shared
parameter. The polynomial surcharge depends only on the old site count
and the maximum incident energy. -/
theorem bounded_forms (F : Type) [Field F] : BoundedForms F := by
  intro A _ _ _ f hf z hz B t ht hbase s hs M w hw T hT
  by_cases hempty : w = []
  · subst w
    simp only [List.map_nil, List.prod_nil] at hT ⊢
    rw [← (Tensor.padding Unit).one] at hT
    rw [← map_one f]
    exact hf (((Tensor.padding Unit).le_iff _ _).mp hT)
  have hn := List.length_pos_of_ne_nil hempty
  have he : ∀ j i, w.get j i ≤ M := fun j => hw _ (w.get_mem j)
  obtain ⟨c, hc⟩ := Added.principal z hz s hs w.get M he
  rw [← List.ofFn_get w, List.map_ofFn] at hT ⊢
  erw [List.prod_ofFn] at hT ⊢
  exact Added.price_product f hf z B t ht hbase s M w.get hn he T hT c hc

end Unification.OmegaNetworks.Routing
end

/-! # Splitting a homogeneous state into consecutive groups of species -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Chunk

open Finset Plant
variable {M d e : ℕ}

abbrev Shape (M e : ℕ) := {b : Fin M → Fin (e + 1) // ∑ i, (b i).val = e}

abbrev Cells (d : ℕ) (b : Shape M e) := ∀ i, Level d (b.val i).val

def join (u : Fin M → Wedge d) : Wedge (M * d) :=
  pack (fun i => slice (u (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2)

def split (u : Wedge (M * d)) (i : Fin M) : Wedge d :=
  pack (fun j => slice u (finProdFinEquiv (i, j)))

@[simp] theorem split_join (u : Fin M → Wedge d) (i : Fin M) : split (join u) i = u i := by
  simp only [split, join, slice_pack, Equiv.symm_apply_apply, pack_slice]

@[simp] theorem join_split (u : Wedge (M * d)) : join (split u) = u := by
  simp only [join, split, slice_pack, Prod.mk.eta, Equiv.apply_symm_apply, pack_slice]

theorem energy_join (u : Fin M → Wedge d) : energy (join u).val = ∑ i, energy (u i).val := by
  rw [join, energy_pack, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, ← energy_pack, pack_slice]

def put (v : Σ b : Shape M e, Cells d b) : Level (M * d) e :=
  ⟨join (fun i => (v.2 i).val), by
    rw [energy_join]
    exact (sum_congr rfl fun i _ => (v.2 i).property).trans v.1.property⟩

def states (M d e : ℕ) : (Σ b : Shape M e, Cells d b) ≃ Level (M * d) e := by
  refine Equiv.ofBijective put ⟨?_, ?_⟩
  · rintro ⟨b, x⟩ ⟨c, y⟩ h
    have he (i) : (x i).val = (y i).val := by
      simpa only [put, split_join] using congrArg (fun u => split u.val i) h
    have : b = c := Subtype.ext (funext fun i => Fin.ext <|
      (x i).property.symm.trans ((congrArg (fun t => energy t.val) (he i)).trans (y i).property))
    subst c
    rw [show x = y from funext fun i => Subtype.ext (he i)]
  · intro u
    have he : ∑ i, energy (split u.val i).val = e := by rw [← energy_join, join_split, u.property]
    let b : Shape M e := ⟨fun i => ⟨energy (split u.val i).val, Nat.lt_succ_of_le (by
      exact (single_le_sum (fun i _ => Nat.zero_le (energy (split u.val i).val)) (mem_univ i)).trans_eq he)⟩, he⟩
    exact ⟨⟨b, fun i => ⟨split u.val i, rfl⟩⟩, Subtype.ext (join_split _)⟩

theorem states_val (b : Shape M e) (x : Cells d b) :
    (states M d e ⟨b, x⟩).val = join (fun i => (x i).val) := rfl

end Unification.OmegaNetworks.Sphere.Chunk
end

section
/-! # Splitting a sphere into smaller spheres at prescribed chunk energies -/

namespace Unification.OmegaNetworks.Sphere.Chunk

open Finset Plant
variable {A F : Type*} [Field F] {M d : ℕ}

private theorem expand (z : A → F) (xs : A → Wedge d) (l : List A) :
    wick fieldKernel (bundle z xs l) =
      (-1 : F) ^ shuffle (fun i j => energy (slice (xs i) j).val) (List.finRange d) l *
        ∏ j, wick fieldKernel (bundle z (fun i => slice (xs i) j) l) := by
  have h := wick_species z (fun i j => slice (xs i) j) (fun i j => energy (slice (xs i) j).val)
    (fun i j => (energy_mod_two _).symm) l
  simp only [pack_slice] at h
  exact h

private theorem energy_slices (x : Wedge d) : ∑ j, energy (slice x j).val = energy x.val := by
  rw [← energy_pack, pack_slice]

/-- The sign is determined by the outer index of chunk energies. -/
theorem wick_chunks (z : A → F) (e : A → ℕ) (b : ∀ i, Shape M (e i))
    (u : ∀ i, Cells d (b i)) (l : List A) :
    wick fieldKernel (bundle z (fun i => (states M d (e i) ⟨b i, u i⟩).val) l) =
      (-1 : F) ^ shuffle (fun i j => ((b i).val j).val) (List.finRange M) l *
        ∏ j, wick fieldKernel (bundle z (fun i => (u i j).val) l) := by
  let xs (i : A) := join (fun j => (u i j).val)
  have he (i j k) : slice (xs i) (finProdFinEquiv (j, k)) = slice (u i j).val k := by
    simp only [xs, join, slice_pack, Equiv.symm_apply_apply]
    exact congrArg (fun j => slice (u i j).val k) (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, k)))
  simp only [states_val]
  change wick fieldKernel (bundle z xs l) = _
  rw [expand, shuffle_blocks, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [he, energy_slices, show ∀ i j, energy (u i j).val.val = ((b i).val j).val
    from fun i j => (u i j).property, pow_add, ← prod_pow_eq_pow_sum, mul_assoc, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun j _ => (expand z (fun i => (u i j).val) l).symm

end Unification.OmegaNetworks.Sphere.Chunk
end

/-! # Binary widths of a homogeneous leg and its chunks -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Chunk

open Finset Real

def width (d e : ℕ) := ⌈4 * sqrt ((d : ℝ) * e)⌉₊

theorem width_le (d e : ℕ) : (width d e : ℝ) ≤ 4 * sqrt ((d : ℝ) * e) + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

theorem card_le (d e : ℕ) : Fintype.card (Level d e) ≤ 2 ^ width d e := by
  have hlog : (1 / 2 : ℝ) ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have hcost : 2 * sqrt ((d : ℝ) * e) ≤ width d e * log 2 := by
    have h := mul_le_mul (Nat.le_ceil (4 * sqrt ((d : ℝ) * e))) hlog (by norm_num) (by positivity)
    unfold width
    linarith
  have h := (card_level d e).trans (exp_le_exp.mpr hcost)
  rw [exp_nat_mul, exp_log (by norm_num)] at h
  exact_mod_cast h

theorem total_width {M e : ℕ} (d : ℕ) (b : Shape M e) :
    (∑ i, (width d (b.val i).val : ℝ)) ≤ 4 * sqrt ((M : ℝ) * d * e) + M := by
  let f i := sqrt ((d : ℝ) * (b.val i).val)
  have hs : ∑ i, f i ≤ sqrt ((M : ℝ) * d * e) := by
    apply (le_sqrt (by unfold f; positivity) (by positivity)).mpr
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    have h (i) : f i ^ 2 = (d : ℝ) * (b.val i).val := sq_sqrt (by positivity)
    rw [card_univ, Fintype.card_fin]
    simp only [h, ← mul_sum, ← Nat.cast_sum, b.2, mul_assoc]
  calc
    _ ≤ ∑ i, (4 * f i + 1) := sum_le_sum fun i _ => width_le d _
    _ = 4 * (∑ i, f i) + M := by simp [sum_add_distrib, mul_sum]
    _ ≤ _ := by linarith

end Unification.OmegaNetworks.Sphere.Chunk
end

/-!
# Private spheres as universal tensors

Give each leg twice the target width. A spectral point can transmit
the target from the same auxiliary position used in the sphere lower
bound. The cost of transmitting a binary common label shows that the
extra width supplies a strict margin, uniform in the spectral point.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Private

open Sphere Spectral Finset Filter

variable {F K A : Type} [Field F] [Field K] [Algebra F K]
  [Fintype A] [DecidableEq A] [Nonempty A]

theorem map_kernel {r : ℕ} (x y : Site F r) :
    algebraMap F K (fieldKernel x y) =
      fieldKernel (algebraMap F K x.1, x.2) (algebraMap F K y.1, y.2) := by
  simp [fieldKernel, Sphere.coeff, apply_ite (algebraMap F K)]

omit [DecidableEq A] in
theorem map_sphere (z : A → F) (e : A → ℕ) :
    Tensor.map (algebraMap F K) (sphereTensor z e) =
      sphereTensor (algebraMap F K ∘ z) e := by
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  erw [Raw.coeff_map, Raw.coeff_ofTable, Raw.coeff_ofTable]
  change algebraMap F K (sphereForm z e x) = sphereForm (algebraMap F K ∘ z) e x
  change States 1 e at x
  unfold sphereForm
  rw [wick_hom]
  simp only [map_kernel, Function.comp_apply]

/-- The largest doubled energy of a leg at the given width cap. -/
def cap (t : ℝ) : ℕ := ⌊(t / entropy) ^ 2⌋₊

theorem cap_iff {t : ℝ} (ht : 0 ≤ t) (e : ℕ) : e ≤ cap t ↔ width e ≤ t := by
  unfold cap width
  rw [Nat.le_floor_iff (sq_nonneg _), mul_comm, ← le_div_iff₀ entropy_pos,
    Real.sqrt_le_iff, and_iff_right (div_nonneg ht entropy_pos.le)]

abbrev Bounds (a : A → ℝ) := (i : A) → Fin (cap (a i) + 1)

/-- The direct sum over the allowed energy profiles. -/
def universalSphere (z : A → F) (a : A → ℝ) : Tensor F A :=
  ∑ e : Bounds a, sphereTensor z (fun i => (e i).val)

private theorem universal_contains (z : A → F) (a : A → ℝ) (e : A → ℕ)
    (h : ∀ i, e i ≤ cap (a i)) : sphereTensor z e ≤ universalSphere z a := by
  classical
  let j : Bounds a := fun i => ⟨e i, Nat.lt_succ_of_le (h i)⟩
  unfold universalSphere
  rw [← sum_erase_add _ _ (mem_univ j)]
  have he := Tensor.add_le_add_right 0
    (∑ t ∈ univ.erase j, sphereTensor z (fun i => (t i).val)) (sphereTensor z e) (Tensor.zero_le _)
  rwa [zero_add] at he

private theorem universal_nonzero (z : A → F) (a : A → ℝ) : universalSphere z a ≠ 0 := by
  intro hz
  have he := universal_contains z a (fun _ => 0) (fun _ => Nat.zero_le _)
  rw [hz] at he
  have hv := le_antisymm he (Tensor.zero_le _)
  apply sphereForm_vacuum z
  funext x
  exact (Raw.coeff_ofTable _ _ x).symm.trans ((Tensor.ofRaw_eq_zero _).mp hv x)

theorem of_prices (z : A → F) (n : ℕ) (hn : 0 < n) (a : A → ℝ) (ε : ℝ)
    (hε : 0 < ε) (ha : ∀ i, 2 * ε ≤ a i)
    (price : ∀ f : Tensor K A →+* ℝ, Monotone f →
      ∃ g : Tensor K (A ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
        ∃ e : A → ℕ, (∀ i, width (e i) ≤ n * (2 * a i)) ∧
          n * ((∑ i, 2 * a i * Tensor.dist g (.inl i) (.inr ())) - ε) ≤
            Real.log (f (sphereTensor (algebraMap F K ∘ z) e)))
    (U : Raw F A) (hU : ∀ i, Real.log (Fintype.card (U.leg i)) ≤ n * a i) :
    ∃ C : ℕ, ∀ d : ℕ, (Tensor.ofRaw U) ^ d ≤
      (C : Tensor F A) * (universalSphere z (fun i => n * (2 * a i))) ^ d := by
  classical
  let V := universalSphere z (fun i => n * (2 * a i))
  have hv : V ≠ 0 := universal_nonzero _ _
  apply Spectrum.strictComparison Tensor.add_le_add_right Tensor.mul_le_mul_left
    Tensor.zero_le Tensor.one_le Tensor.exists_bound hv
  intro f hf
  let p := NNReal.toRealHom.comp f
  have hp : Monotone p := fun _ _ h => hf h
  change p (Tensor.ofRaw U) < p V
  have hv' : 0 < p V := zero_lt_one.trans_le (Tensor.value_one_le hp hv)
  by_cases hz : Tensor.ofRaw U = 0
  · simpa [hz] using hv'
  have hu' : 0 < p (Tensor.ofRaw U) := zero_lt_one.trans_le (Tensor.value_one_le hp hz)
  obtain ⟨p', hp', he⟩ := Tensor.extend_field_real (L := K) p hp
  obtain ⟨g, hg, he', e, hw, hl⟩ := price p' hp'
  let v i := Tensor.dist g (.inl i) (.inr ())
  have hb (i) : 0 ≤ v i := Tensor.dist_nonneg g hg _ _
  let E := ∑ i, a i * v i
  have energy_low : 2 * ε ≤ E := calc
    _ ≤ 2 * ε * ∑ i, v i :=
      le_mul_of_one_le_right (by positivity) (Tensor.preparation_lower hg he')
    _ = ∑ i, 2 * ε * v i := mul_sum _ _ _
    _ ≤ E := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hb i)
  have hprep := Tensor.preparation hg (U.map (algebraMap F K))
  rw [he', ← Tensor.map_ofRaw, he] at hprep
  have upper : Real.log (p (Tensor.ofRaw U)) ≤ n * E := hprep.trans (by
    unfold E
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    change v i * Real.log (Fintype.card (U.leg i)) ≤ _
    calc
      _ ≤ v i * (n * a i) := mul_le_mul_of_nonneg_left (hU i) (hb i)
      _ = _ := by ring)
  have hmul : (∑ i, 2 * a i * v i) = 2 * E := by simp only [E, mul_sum, mul_assoc]
  change (n : ℝ) * ((∑ i, 2 * a i * v i) - ε) ≤ _ at hl
  rw [hmul, ← map_sphere, he] at hl
  have hgap : (n : ℝ) * E < Real.log (p (sphereTensor z e)) :=
    (mul_lt_mul_of_pos_left (by linarith) (Nat.cast_pos.mpr hn)).trans_le hl
  have hcap : sphereTensor z e ≤ V := universal_contains _ _ e fun i =>
    (cap_iff ((width_nonneg (e i)).trans (hw i)) _).mpr (hw i)
  have hpos : 0 < p (sphereTensor z e) := by
    by_cases h : sphereTensor z e = 0
    · simp only [h, map_zero, Real.log_zero] at hgap
      exact (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg n) (by linarith)) hgap).elim
    · exact zero_lt_one.trans_le (Tensor.value_one_le hp h)
  exact (Real.log_lt_log_iff hu' hv').mp
    ((upper.trans_lt hgap).trans_le (Real.log_le_log hpos (hp hcap)))

end Unification.OmegaNetworks.Routing.Private
end

/-! # Local matrices implementing a private state on each chosen profile -/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Private

open Finset Spectral Sphere

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

abbrev Selector (widths : A → ℝ) (C d : ℕ) := Fin C × (Fin d → Bounds widths)

abbrev leg {widths : A → ℝ} {C d : ℕ} (v : Selector widths C d) (i : A) :=
  ∀ j, Level 1 (v.2 j i).val

def sources (z : A → F) {widths : A → ℝ} {C d : ℕ} (v : Selector widths C d)
    (x : ∀ i, leg v i) : F :=
  ∏ j, sphereForm z (fun i => (v.2 j i).val) (fun i => x i j)

private theorem expand_source (z : A → F) (widths : A → ℝ) (C d : ℕ) :
    (C : Tensor F A) * universalSphere z widths ^ d =
      ∑ v : Selector widths C d, Tensor.ofRaw (Raw.ofTable (leg v) (sources z v)) := by
  classical
  let T (e : Bounds widths) := sphereTensor z (fun i => (e i).val)
  have hd : universalSphere z widths ^ d = ∑ w : Fin d → Bounds widths, ∏ j, T (w j) := by
    rw [← Fintype.prod_sum (fun (_ : Fin d) (w : Bounds widths) => T w)]
    simp [T, universalSphere]
  rw [hd, Fintype.sum_prod_type]
  have he (i : Fin C) (v : Fin d → Bounds widths) :
      Tensor.ofRaw (Raw.ofTable (leg (i, v)) (sources z (i, v))) = ∏ j, T (v j) :=
    (Tensor.product_tables (fun j a => Level 1 (v j a).val)
      (fun j => sphereForm z (fun a => (v j a).val))).symm
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The common selector is internal. Once it is fixed, each map can
read only the state at its own site across the selected blocks. -/
theorem local_matrices (z : A → F) (widths : A → ℝ) (C d : ℕ)
    (X : A → Type) [∀ i, Fintype (X i)] (J : (∀ i, X i) → F)
    (h : (Tensor.ofRaw (Raw.ofTable X J)) ^ d ≤ (C : Tensor F A) * universalSphere z widths ^ d) :
    ∃ L : (v : Selector widths C d) → (i : A) → (Fin d → X i) → leg v i → F,
      ∀ x : (i : A) → Fin d → X i, (∏ j, J (fun i => x i j)) =
        ∑ v, ∑ y : ∀ i, leg v i, (∏ i, L v i (x i) (y i)) * sources z v y := by
  classical
  have target := Tensor.product_tables (fun _ : Fin d => X) (fun _ => J)
  simp only [prod_const, card_univ, Fintype.card_fin] at target
  rw [target, expand_source] at h
  obtain ⟨L, hL⟩ := (Raw.restriction_sum_iff _ _ _).mp h
  refine ⟨L, fun x => ?_⟩
  have e := hL x
  erw [Raw.coeff_ofTable] at e
  rw [e]
  refine sum_congr rfl fun v _ => ?_
  unfold Raw.applyLocal
  rw [Raw.expand]
  refine sum_congr rfl fun y _ => ?_
  erw [Raw.coeff_ofTable]

end Unification.OmegaNetworks.Routing.Private
end

/-! # Uniform comparison with the direct sum of bounded sphere levels -/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Private

open Sphere Spectral Filter

variable {F K A : Type} [Field F] [Field K] [Algebra F K] [Infinite K]
  [Fintype A] [DecidableEq A] [Nonempty A]

/-- Under shared-parameter pricing over an infinite extension, all the
restrictions are over the original field. Their multiplicative overhead
can depend on the target, but not on the tensor power. -/
theorem universal (sync : Prices.SharedPrice K) (z : A → F) (hz : Function.Injective z)
    (a : A → ℝ) (ha : ∀ i, 0 < a i) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Raw F A, (∀ i, Real.log (Fintype.card (U.leg i)) ≤ n * a i) →
      ∃ C : ℕ, ∀ d : ℕ, (Tensor.ofRaw U) ^ d ≤
        (C : Tensor F A) * (universalSphere z (fun i => n * (2 * a i))) ^ d := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
  have he := (bounded_forms K).weighted sync
  have hz' : Function.Injective (algebraMap F K ∘ z) := (algebraMap F K).injective.comp hz
  have hw := prescribed_widths he (wireProbe K) _ hz' (fun j => 2 * a j)
    (fun j => mul_pos (by norm_num) (ha j)) (half_pos (ha i))
  filter_upwards [hw, eventually_gt_atTop 0] with n hn hpos
  exact of_prices z n hpos a _ (half_pos (ha i))
    (fun j => by linarith [hi j (Finset.mem_univ j)]) hn

/-- The same width at every mark suffices for a block of binary rows. -/
theorem binary_matrices (sync : Prices.SharedPrice K) (z : A → F) (hz : Function.Injective z) :
    ∀ᶠ b : ℕ in atTop, ∀ J : (A → Fin b → Bool) → F,
      ∃ C : ℕ, ∀ d : ℕ, ∃ L : (v : Selector (fun _ : A => 2 * (b : ℝ)) C d) →
          (i : A) → (Fin d → Fin b → Bool) → leg v i → F,
        ∀ x : A → Fin d → Fin b → Bool, (∏ j, J (fun i => x i j)) =
          ∑ v, ∑ y : ∀ i, leg v i, (∏ i, L v i (x i) (y i)) * sources z v y := by
  filter_upwards [universal sync z hz (fun _ => 1) (by simp)] with b h
  intro J
  obtain ⟨C, hC⟩ := h (Raw.ofTable (fun _ => Fin b → Bool) J) (by
    intro i
    change Real.log (Fintype.card (Fin b → Bool)) ≤ (b : ℝ) * 1
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  refine ⟨C, fun d => local_matrices z _ C d _ J ?_⟩
  simpa only [mul_one, mul_comm (b : ℝ)] using hC d

end Unification.OmegaNetworks.Routing.Private
end

/-! # A private sphere on the packed species -/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Private

open Finset Sphere Plant
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A] [Field F]

/-- Push independent finite sums forward along site maps. Different
preimages of one local label contribute additively. -/
theorem local_push {X Y : A → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (f : ∀ i, X i → Y i) (w : ∀ i, X i → F) (T : (∀ i, Y i) → F) :
    (∑ y : ∀ i, Y i, (∏ i, ∑ x, if f i x = y i then w i x else 0) * T y) =
      ∑ x : ∀ i, X i, (∏ i, w i (x i)) * T (fun i => f i (x i)) := by
  simp_rw [Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_eq_single (fun i => f i (x i))]
  · simp
  · intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [prod_eq_zero (mem_univ i) (ite_eq_right (Ne.symm hi)), zero_mul]

variable {a : A → ℝ} {C d : ℕ}

def profile (v : Selector a C d) (i : A) : ℕ := ∑ j, (v.2 j i).val

def packed (v : Selector a C d) (i : A) (x : leg v i) : Level d (profile v i) :=
  ⟨Plant.pack (fun j => (x j).val), by rw [energy_pack]; exact sum_congr rfl (fun j _ => (x j).2)⟩

def value {r : ℕ} (z : A → F) {e : A → ℕ} (x : States r e) : F :=
  wick fieldKernel (bundle z (fun i => (x i).val) univ.toList)

omit [DecidableEq A] in
private theorem one_species (z : A → F) (e : A → ℕ) (x : States 1 e) :
    value z x = sphereForm z e x := by
  unfold sphereForm
  rw [← wick_map fieldKernel (fun i : A × Mode 1 => (z i.1, i.2))]
  simp [value, bundle, inputs, marksAt, List.map_flatMap, Function.comp_def]

def parity (v : Selector a C d) : ℕ :=
  shuffle (fun i j => (v.2 j i).val) (List.finRange d) univ.toList

omit [DecidableEq A] in
theorem packed_value (z : A → F) (v : Selector a C d) (x : ∀ i, leg v i) :
    sources z v x = (-1 : F) ^ parity v * value z (fun i => packed v i (x i)) := by
  have hp (i j) : (x i j).val.val.length % 2 = (v.2 j i).val % 2 :=
    (energy_mod_two _).symm.trans (congrArg (· % 2) (x i j).2)
  have h := wick_species z (fun i j => (x i j).val) (fun i j => (v.2 j i).val) hp univ.toList
  change value z (fun i => packed v i (x i)) = (-1 : F) ^ parity v *
    ∏ j, value z (fun i => x i j) at h
  rw [h, ← mul_assoc, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow, sources, one_species]

/-- Pack the product of selected one-species spaces into prescribed
levels of a single private sphere. The order sign is fixed by the selector. -/
theorem local_packed (z : A → F) (v : Selector a C d) (L : ∀ i, leg v i → F) :
    (∑ y : ∀ i, leg v i, (∏ i, L i (y i)) * sources z v y) =
      (-1 : F) ^ parity v * ∑ y : States d (profile v),
        (∏ i, ∑ x, if packed v i x = y i then L i x else 0) * value z y := by
  refine Eq.trans ?_ (congrArg ((-1 : F) ^ parity v * ·) (local_push (packed v) L (value z)).symm)
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [packed_value, mul_left_comm]

end Unification.OmegaNetworks.Routing.Private
end

/-!
# Realizing the signed joint state

The signature exchanging blocks depends only on their occupancy counts
at each mark. Include these counts in the common selector and check
them locally. The signature within a block is part of its input table.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Private

open Finset Sphere Plant Filter
open scoped Classical
variable {F K A : Type} [Field F] [Fintype A] [DecidableEq A] {n d b C : ℕ}

/-- The coefficient across all species after ordering by marks. -/
def signed (rows : List A) (J : (A → Bool) → F) (x : A → Fin n → Bool) :=
  (-1 : F) ^ shuffle (fun i j => (x i j).toNat) (List.finRange n) rows *
    ∏ j, J (fun i => x i j)

def blocks (x : Fin (d * b) → Bool) (j : Fin d) (k : Fin b) := x (finProdFinEquiv (j, k))

def counts (x : Fin (d * b) → Bool) (j : Fin d) : Fin (b + 1) :=
  ⟨∑ k, (blocks x j k).toNat, Nat.lt_succ_of_le (calc
    _ ≤ ∑ _ : Fin b, 1 := sum_le_sum fun k _ => by cases blocks x j k <;> decide
    _ = b := by simp)⟩

theorem sum_counts (x : Fin (d * b) → Bool) :
    ∑ j, (counts x j).val = energy (occupancy x).val := by
  rw [energy_occupancy, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rfl

abbrev Counts (A : Type) (b d : ℕ) := A → Fin d → Fin (b + 1)

def inter (rows : List A) (m : Counts A b d) :=
  shuffle (fun i j => (m i j).val) (List.finRange d) rows

omit [Fintype A] [DecidableEq A] in
theorem signed_blocks (rows : List A) (J : (A → Bool) → F) (x : A → Fin (d * b) → Bool) :
    signed rows J x = (-1 : F) ^ inter rows (fun i => counts (x i)) *
      ∏ j, signed rows J (fun i => blocks (x i) j) := by
  rw [signed, shuffle_blocks, pow_add, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [signed, prod_mul_distrib, prod_pow_eq_pow_sum, mul_assoc, inter, counts, blocks]

abbrev Selection (A : Type) (b C d : ℕ) :=
  Counts A b d × Selector (fun _ : A => 2 * (b : ℝ)) C d

def energyA (v : Selection A b C d) (i : A) := ∑ j, (v.1 i j).val

abbrev energyB (v : Selection A b C d) := profile v.2

def sign (rows : List A) (v : Selection A b C d) := inter rows v.1 + parity v.2

/-- The only coupling between distinct marks, beyond the private sphere
itself, is the common selection. Both energies are known from it. -/
theorem private_joint [Field K] [Infinite K] [Algebra F K] [Nonempty A]
    (sync : Prices.SharedPrice K) (z : A → F) (hz : Function.Injective z) :
    ∀ᶠ b : ℕ in atTop, ∀ (rows : List A) (J : (A → Bool) → F),
      ∃ C : ℕ, ∀ d : ℕ,
        ∃ L : (v : Selection A b C d) → (i : A) → (Fin (d * b) → Bool) → Level d (energyB v i) → F,
          (∀ v i x y, L v i x y ≠ 0 → energy (occupancy x).val = energyA v i) ∧
          ∀ x : A → Fin (d * b) → Bool, signed rows J x =
            ∑ v, (-1 : F) ^ sign rows v *
              ∑ y : States d (energyB v), (∏ i, L v i (x i) (y i)) * value z y := by
  filter_upwards [binary_matrices sync z hz] with b hb
  intro rows J
  obtain ⟨C, hC⟩ := hb (signed rows J)
  refine ⟨C, fun d => ?_⟩
  obtain ⟨L, hL⟩ := hC d
  let W (v : Selection A b C d) (i : A) (x : Fin (d * b) → Bool) (y : Level d (energyB v i)) : F :=
    if v.1 i = counts x then ∑ k, if packed v.2 i k = y then L v.2 i (blocks x) k else 0 else 0
  refine ⟨W, ?_, ?_⟩
  · intro v i x y h
    have e : v.1 i = counts x := by by_contra! h'; simp [W, h'] at h
    rw [energyA, e, sum_counts]
  intro x
  let m i := counts (x i)
  rw [signed_blocks, hL, mul_sum, Fintype.sum_prod_type (α₁ := Counts A b d), Fintype.sum_eq_single m]
  · refine sum_congr rfl fun v _ => ?_
    rw [local_packed z v (fun i => L v i (blocks (x i)))]
    simp only [sign, m, W, ↓reduceIte, pow_add, mul_assoc]
  · intro k hk
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    apply sum_eq_zero
    intro v _
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro y _
    rw [prod_eq_zero (mem_univ i) (by simp [W, m] at hi ⊢; exact fun he => (hi he).elim), zero_mul]

end Unification.OmegaNetworks.Routing.Private
end

/-! # Energy and selector costs of the private sphere -/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Private

open Finset Sphere Filter
variable {A : Type} {b C d : ℕ}

/-- Absolute constant for the private energy bound. -/
def energyConstant := ⌈(2 / entropy) ^ 2⌉₊

theorem cap_le (b : ℕ) : cap (2 * (b : ℝ)) ≤ energyConstant * b ^ 2 := by
  have ht := Nat.floor_le (sq_nonneg (2 * (b : ℝ) / entropy))
  change (cap (2 * (b : ℝ)) : ℝ) ≤ _ at ht
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow]
  refine ht.trans ?_
  rw [mul_div_right_comm, mul_pow]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _)

theorem energyA_le (v : Selection A b C d) (i : A) : energyA v i ≤ d * b := by
  unfold energyA
  calc
    _ ≤ ∑ _ : Fin d, b := sum_le_sum fun j _ => Nat.le_of_lt_succ (v.1 i j).isLt
    _ = _ := by simp

theorem energyB_le (v : Selection A b C d) (i : A) :
    energyB v i ≤ d * (energyConstant * b ^ 2) := by
  unfold energyB profile
  calc
    _ ≤ ∑ _ : Fin d, energyConstant * b ^ 2 := sum_le_sum fun j _ =>
      (Nat.le_of_lt_succ (v.2.2 j i).isLt).trans (cap_le b)
    _ = _ := by simp

variable (A) [Fintype A] [DecidableEq A]

private theorem card_selection (b C d : ℕ) :
    Fintype.card (Selection A b C d) =
      C * (((b + 1) * (cap (2 * (b : ℝ)) + 1)) ^ Fintype.card A) ^ d := by
  simp only [Selection, Selector, Counts, Bounds, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, mul_pow, ← pow_mul]
  ac_rfl

omit [DecidableEq A] in
private theorem selector_rate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop,
      (((b + 1) * (cap (2 * (b : ℝ)) + 1) : ℕ) : ℝ) ^ Fintype.card A ≤ Real.exp (ε * b) := by
  let m := Fintype.card A
  let t := 2 * ((energyConstant : ℝ) + 1)
  have ht : 0 ≤ t := by unfold t; positivity
  have h := (isLittleO_pow_exp_pos_mul_atTop (3 * m) hε).const_mul_left (t ^ m)
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (h.bound zero_lt_one)]
    with b hb h
  have hb' : 1 ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hcap : (cap (2 * (b : ℝ)) : ℝ) ≤ energyConstant * (b : ℝ) ^ 2 := by exact_mod_cast cap_le b
  have h' : t ^ m * (b : ℝ) ^ (3 * m) ≤ Real.exp (ε * b) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg ht] using h
  push_cast
  calc
    _ ≤ ((2 * (b : ℝ)) * (((energyConstant : ℝ) + 1) * b ^ 2)) ^ m := by
      gcongr
      · linarith
      · nlinarith
    _ = t ^ m * (b : ℝ) ^ (3 * m) := by rw [pow_mul, ← mul_pow]; congr 1; unfold t; ring
    _ ≤ _ := h'

/-- Any prescribed selector rate is available by choosing the block
size first and then the number of blocks. -/
theorem selector_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ C : ℕ, ∀ᶠ d : ℕ in atTop,
      (Fintype.card (Selection A b C d) : ℝ) ≤ Real.exp (ε * d * b) := by
  filter_upwards [selector_rate A (half_pos hε), eventually_gt_atTop 0] with b h hb
  intro C
  let v := ε / 2 * (b : ℝ)
  have hv : 0 < v := mul_pos (half_pos hε) (Nat.cast_pos.mpr hb)
  have hd := Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hv)
  filter_upwards [hd.eventually_ge_atTop (C : ℝ)] with d hd
  rw [card_selection, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  calc
    _ ≤ Real.exp (v * d) * (Real.exp v) ^ d :=
      mul_le_mul hd (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; unfold v; ring

end Unification.OmegaNetworks.Routing.Private
end

/-! # Both spheres have prescribed total energies at every auxiliary mark -/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Private

open Finset Sphere Plant Filter
open scoped Classical

variable {F K A : Type} [Field F] [Fintype A] [DecidableEq A] {r b C d : ℕ}

/-- Push the supported occupancy assignments onto the prescribed energy
level. The equality check is on the full ordered wedge. -/
private theorem push_level (e : A → ℕ) (c : A → (Fin r → Bool) → F)
    (hc : ∀ i x, c i x ≠ 0 → energy (occupancy x).val = e i) (T : (A → Wedge r) → F) :
    (∑ y : States r e, (∏ i, ∑ x, if occupancy x = (y i).val then c i x else 0) *
      T (fun i => (y i).val)) =
      ∑ x : A → Fin r → Bool, (∏ i, c i (x i)) * T (fun i => occupancy (x i)) := by
  simp_rw [Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : ∀ i, c i (x i) ≠ 0
  · let y : States r e := fun i => ⟨occupancy (x i), hc i _ (h i)⟩
    rw [Fintype.sum_eq_single y]
    · simp [y]
    · intro z hz
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      have ne : occupancy (x i) ≠ (z i).val := fun eq => hi (Subtype.ext eq.symm)
      rw [prod_eq_zero (mem_univ i) (ite_eq_right ne), zero_mul]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) hi, zero_mul]
    apply sum_eq_zero
    intro y _
    rw [prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]

/-- One local coupling matrix per auxiliary mark. -/
abbrev Coupling (F : Type) (v : Selection A b C d) :=
  ∀ i, Level (d * b) (energyA v i) → Level d (energyB v i) → F

def couple (z : A → F) (v : Selection A b C d) (L : Coupling F v)
    (T : (A → Wedge (d * b)) → F) :=
  ∑ y : States d (energyB v), ∑ x : States (d * b) (energyA v),
    (∏ i, L i (x i) (y i)) * T (fun i => (x i).val) * value z y

theorem private_levels [Field K] [Infinite K] [Algebra F K] [Nonempty A]
    (sync : Prices.SharedPrice K) (z : A → F) (hz : Function.Injective z) :
    ∀ᶠ b : ℕ in atTop, ∀ (rows : List A) (J : (A → Bool) → F),
      ∃ C : ℕ, ∀ d : ℕ,
        ∃ L : (v : Selection A b C d) → Coupling F v,
          ∀ T : (A → Wedge (d * b)) → F,
            (∑ x : A → Fin (d * b) → Bool, signed rows J x * T (fun i => occupancy (x i))) =
              ∑ v, (-1 : F) ^ sign rows v * couple z v (L v) T := by
  filter_upwards [private_joint sync z hz] with b hb
  intro rows J
  obtain ⟨C, hC⟩ := hb rows J
  refine ⟨C, fun d => ?_⟩
  obtain ⟨L, hL, he⟩ := hC d
  let W (v : Selection A b C d) : Coupling F v :=
    fun i a b => ∑ x, if occupancy x = a.val then L v i x b else 0
  refine ⟨W, fun T => ?_⟩
  simp_rw [he, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  unfold couple
  apply sum_congr rfl
  intro y _
  have h := push_level (energyA v) (fun i x => L v i x (y i)) (fun i x => hL v i x _) T
  rw [← sum_mul]
  rw [show (∑ x : States (d * b) (energyA v), (∏ i, W v i (x i) (y i)) *
    T (fun i => (x i).val)) = _ from h, sum_mul]
  exact sum_congr rfl (fun _ _ => mul_right_comm _ _ _)

end Unification.OmegaNetworks.Routing.Private
end

/-!
# Public energies and a private selector

The outer index records just the total energy at each auxiliary mark
of each sphere. Its size is polynomial in the number of species.
The short private selector is summed internally.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Private

open Finset Sphere Plant Filter
open scoped Classical

variable {F K : Type} [Field F] {n b d : ℕ}

/-- The two total doubled energies at each auxiliary mark. -/
abbrev Shape (n b d : ℕ) :=
  (Fin n → Fin (d * b + 1)) × (Fin n → Fin (d * (energyConstant * b ^ 2) + 1))

def shape {C : ℕ} (v : Selection (Fin n) b C d) : Shape n b d :=
  (fun i => ⟨energyA v i, Nat.lt_succ_of_le (energyA_le v i)⟩,
    fun i => ⟨energyB v i, Nat.lt_succ_of_le (energyB_le v i)⟩)

theorem card_shape (n b d : ℕ) : Fintype.card (Shape n b d) =
    ((d * b + 1) * (d * (energyConstant * b ^ 2) + 1)) ^ n := by
  simp only [Shape, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow]

abbrev Tables (F : Type) (p : Shape n b d) :=
  ∀ i : Fin n, Level (d * b) (p.1 i).val → Level d (p.2 i).val → F

def term (z : Fin n → F) (p : Shape n b d) (U : Tables F p)
    (T : (Fin n → Wedge (d * b)) → F) :=
  ∑ y : States d (fun i => (p.2 i).val), ∑ x : States (d * b) (fun i => (p.1 i).val),
    (∏ i, U i (x i) (y i)) * T (fun i => (x i).val) *
      wick fieldKernel (bundle z (fun i => (y i).val) (List.finRange n))

private theorem ordered (z : Fin n → F) (e : Fin n → ℕ) :
    ∃ k : F, ∀ y : States d e,
      value z y = k * wick fieldKernel (bundle z (fun i => (y i).val) (List.finRange n)) := by
  have perm : (univ : Finset (Fin n)).toList.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_finRange _)).mpr (by simp)
  obtain ⟨q, hq⟩ := wick_perm_sites (R := F) (r := d) e perm
  let f (i : Fin n × Mode d) := (z i.1, i.2)
  refine ⟨(-1) ^ q, fun y => ?_⟩
  have h := hq (fun i j => fieldKernel (f i) (f j)) (fun i j => fieldKernel_skew _ _) y []
  simp only [List.nil_append, ← wick_map] at h
  simpa [value, bundle, List.map_flatMap, marksAt, Function.comp_def, f] using h

private theorem move_sign {C : ℕ} (z : Fin n → F) (v : Selection (Fin n) b C d) (L : Coupling F v) :
    ∃ k : F, ∀ T, couple z v L T = k * term z (shape v) L T := by
  obtain ⟨k, hk⟩ := ordered (d := d) z (energyB v)
  refine ⟨k, fun T => ?_⟩
  unfold couple term
  simp only [shape, hk, mul_sum, mul_left_comm _ k, mul_assoc]
  rfl

/-- One selector and one family of local tables per public shape.
The scalar weight can enforce consistency of the private choice. -/
structure Program (F : Type) (n b d : ℕ) where
  labels : ℕ
  scalar : Shape n b d → Fin labels → F
  table : (p : Shape n b d) → Fin labels → Tables F p

def Program.eval (p : Program F n b d) (z : Fin n → F) (T : (Fin n → Wedge (d * b)) → F) : F :=
  ∑ e, ∑ i, p.scalar e i * term z e (p.table e i) T

private theorem compile (z : Fin n → F) {C : ℕ} (L : (v : Selection (Fin n) b C d) → Coupling F v) :
    ∃ p : Program F n b d, p.labels = Fintype.card (Selection (Fin n) b C d) ∧ ∀ T,
      p.eval z T = ∑ v, (-1 : F) ^ sign (List.finRange n) v * couple z v (L v) T := by
  choose k hk using fun v => move_sign z v (L v)
  let e := (Fintype.equivFin (Selection (Fin n) b C d)).symm
  let W (v : Selection (Fin n) b C d) (s : Shape n b d) : Tables F s :=
    if h : shape v = s then h ▸ (show Tables F (shape v) from L v) else fun _ _ _ => 0
  let g (v : Selection (Fin n) b C d) (s : Shape n b d) : F :=
    if s = shape v then (-1 : F) ^ sign (List.finRange n) v * k v else 0
  refine ⟨⟨_, fun s j => g (e j) s, fun s j => W (e j) s⟩, rfl, fun T => ?_⟩
  rw [Program.eval, sum_comm, ← e.sum_comp]
  refine sum_congr rfl fun j _ => ?_
  simp only [g, W, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ↓reduceDIte, hk, mul_assoc]

theorem private_program [Field K] [Algebra F K] [Infinite K] [NeZero n]
    (sync : Prices.SharedPrice K) (z : Fin n ↪ F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ J : (Fin n → Bool) → F, ∀ᶠ d : ℕ in atTop,
      ∃ p : Program F n b d, (p.labels : ℝ) ≤ Real.exp (ε * d * b) ∧
        ∀ T, p.eval z T = ∑ x, signed (List.finRange n) J x * T (fun i => occupancy (x i)) := by
  filter_upwards [private_levels sync z z.injective, selector_small (Fin n) hε] with b hb hs
  intro J
  obtain ⟨C, hC⟩ := hb (List.finRange n) J
  filter_upwards [hs C] with d hd
  obtain ⟨L, h⟩ := hC d
  obtain ⟨p, he, hp⟩ := compile z L
  exact ⟨p, he ▸ hd, fun T => (hp T).trans (h T).symm⟩

end Unification.OmegaNetworks.Routing.Private
end

/-!
# Implanting a wiring table using two spheres

The original marks carry fixed-energy codes, independently for each
species. This includes seam labels. Only the total energy is checked
there, so the rule applies to an arbitrary summation over seam states.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Private

open Finset Sphere Plant Filter
open scoped Classical
variable {F K : Type} [Field F] {m n r b d : ℕ}

abbrev Marks (w : Fin m → ℕ) (r : ℕ) := ∀ i, Level r (r * (8 * w i ^ 2))

def demand (w : Fin m → ℕ) (L : Bits w → F) (X : Marks w r) : F :=
  ∑ σ : (i : Fin m) → bitsAt (w i) r,
    if ∀ i, markCode (w i) r (σ i) = X i then ∏ j, L (fun i => σ i j) else 0

def marked (z : Fin m → F) (y : Fin n → F) {w : Fin m → ℕ}
    (X : Marks w r) (Y : Fin n → Wedge r) : F :=
  wick fieldKernel (bundle y Y (List.finRange n) ++ bundle z (fun i => (X i).val) (List.finRange m))

/-- The thresholds for the block size and number of blocks are uniform
in all three sets of positions, the individual widths and the wiring table. -/
theorem install [Finite F] [Field K] [Algebra F K] [Infinite K] [NeZero n]
    (sync : Prices.SharedPrice K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
      ∀ (m : ℕ) (z : Fin m ↪ F) (y q : Fin n ↪ F), (∀ i j, y j ≠ z i) →
        ∀ w : Fin m → ℕ, (∑ i, 4 * w i) ≤ n → ∀ L : Bits w → F,
          ∃ p : Program F n b d, (p.labels : ℝ) ≤ Real.exp (ε * d * b) ∧
            ∀ X : Marks w (d * b), p.eval q (marked z y X) = demand w L X := by
  have hm := Filter.eventually_all.mpr (fun q : Fin n ↪ F => private_program sync q hε)
  filter_upwards [hm] with b hb
  have hd := Filter.eventually_all.mpr fun q => Filter.eventually_all.mpr (hb q)
  filter_upwards [hd] with d hp
  intro m z y q he w hn L
  obtain ⟨J, _, hJ⟩ := joint_decoded z y he w hn L
  obtain ⟨p, hy, h⟩ := hp q J
  exact ⟨p, hy, fun X => (h (marked z y X)).trans (hJ _ X)⟩

end Unification.OmegaNetworks.Routing.Private
end

/-!
# Sewn pairs of sphere forms

An ordinary assignment is a parameter of the insertion tables. Only
the shared sphere states are summed here. The label can record which
ordinary bits a station reads and its role in the movement procedure.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface

open Finset
open scoped Classical

variable {F T X E V : Type} [Field F] {r t : ℕ}

structure Station (F : Type) (r t : ℕ) (T X : Type) where
  pos : F
  a : ℕ
  b : ℕ
  label : T
  table : X → Level r a → Level t b → F

structure Cell (F : Type) (r t : ℕ) (T E X : Type) where
  ports : List (E × F)
  stations : List (Station F r t T X)

def modes (z : F) (w : Wedge r) : List (Site F r) := w.val.map (z, ·)

def ends (P : ℕ) (h : E → Wedge r) (l : List (E × F)) : List (Site F r) :=
  l.flatMap (fun j => modes (j.2 ^ P) (h j.1))

abbrev Test (F : Type) (r t : ℕ) := List (Site F r) → List (Site F t) → F

def forms : Test F r t := fun a b => wick fieldKernel a * wick fieldKernel b

/-- Expand all insertion tables, passing the ordered sites to a test. -/
def batch (P : ℕ) (x : X) : List (Station F r t T X) → Test F r t → F
  | [], f => f [] []
  | u :: us, f => ∑ a, ∑ b, u.table x a b * batch P x us
      (fun l m => f (modes (u.pos ^ P) a.val ++ l) (modes u.pos b.val ++ m))

def Cell.eval (P : ℕ) (c : Cell F r t T E X) (x : X) (h : E → Wedge r) : F :=
  batch P x c.stations fun l m => forms (l ++ ends P h c.ports) m

/-- Contract every seam at a fixed energy by ordinary basis equality. -/
def eval [Fintype E] [Fintype V] (P : ℕ) (C : V → Cell F r t T E X)
    (d : E → ℕ) (x : X) : F :=
  ∑ a : ∀ e, Level r (d e), ∏ v, Cell.eval P (C v) x (fun e => (a e).val)

end Unification.OmegaNetworks.Sphere.Surface
end

/-! # Linear operations on insertion tables -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface

open Finset
open scoped Classical
variable {F T X E : Type} [Field F] {r t : ℕ} (P : ℕ) (x : X)
variable (u : List (Station F r t T X))

theorem batch_mul_left (c : F) (f : Test F r t) :
    batch P x u (fun p q => c * f p q) = c * batch P x u f := by
  induction u generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [batch, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [ih, mul_left_comm]

theorem batch_mul_right (c : F) (f : Test F r t) :
    batch P x u (fun p q => f p q * c) = batch P x u f * c := by
  simpa only [mul_comm c] using batch_mul_left P x u c f

theorem batch_sum {I : Type*} (s : Finset I) (f : I → Test F r t) :
    batch P x u (fun p q => ∑ i ∈ s, f i p q) = ∑ i ∈ s, batch P x u (f i) := by
  induction u generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [batch]
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun k _ => ?_
    rw [ih, mul_sum]

@[simp] theorem batch_zero : batch P x u (fun _ _ => 0) = 0 := by
  simpa only [zero_mul] using batch_mul_left P x u 0 (fun _ _ => 1)

def sumA := (u.map Station.a).sum
def sumB := (u.map Station.b).sum

omit [Field F] in
@[simp] theorem weight_modes (z : F) (a : Wedge r) : weight (modes z a) = energy a.val := by
  simp [weight, modes, Function.comp_def]

omit [Field F] in
@[simp] theorem weight_append (p q : List (Site F r)) :
    weight (p ++ q) = weight p + weight q := by simp [weight, energy]

/-- Only these pairs of words can occur in the given batch. -/
structure Within (p : List (Site F r)) (q : List (Site F t)) : Prop where
  left : ∀ y ∈ p, ∃ s ∈ u, y.1 = s.pos ^ P
  right : ∀ y ∈ q, ∃ s ∈ u, y.1 = s.pos
  wa : weight p = sumA u
  wb : weight q = sumB u

theorem batch_congr {f g : Test F r t} (h : ∀ p q, Within P u p q → f p q = g p q) :
    batch P x u f = batch P x u g := by
  induction u generalizing f g with
  | nil => exact h [] [] ⟨by simp, by simp, rfl, rfl⟩
  | cons s u ih =>
    simp only [batch]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg (s.table x a b * ·) ?_
    apply ih
    intro p q hw
    apply h
    constructor
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
        exact ⟨s, by simp, rfl⟩
      · obtain ⟨v, hv, he⟩ := hw.left y hy
        exact ⟨v, .tail _ hv, he⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
        exact ⟨s, by simp, rfl⟩
      · obtain ⟨v, hv, he⟩ := hw.right y hy
        exact ⟨v, .tail _ hv, he⟩
    · simp only [weight_append, weight_modes, a.property, hw.wa, sumA, List.map_cons, List.sum_cons]
    · simp only [weight_append, weight_modes, b.property, hw.wb, sumB, List.map_cons, List.sum_cons]

def portWeight (d : E → ℕ) (l : List (E × F)) := (l.map fun p => d p.1).sum

theorem weight_ends (d : E → ℕ) (h : E → Wedge r) (l : List (E × F))
    (hh : ∀ i ∈ l, energy (h i.1).val = d i.1) : weight (ends P h l) = portWeight d l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change weight (modes (i.2 ^ P) (h i.1) ++ ends P h l) = d i.1 + portWeight d l
    rw [weight_append, weight_modes, hh i (by simp), ih (fun j hj => hh j (.tail _ hj))]

theorem mem_ends (h : E → Wedge r) (l : List (E × F)) (y : Site F r)
    (hy : y ∈ ends P h l) : ∃ j ∈ l, y.1 = j.2 ^ P := by
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact ⟨j, hj, rfl⟩

def Cell.test (c : Cell F r t T E X) (h : E → Wedge r) (f : Test F r t) : F :=
  batch P x c.stations fun l m => f (l ++ ends P h c.ports) m

end Unification.OmegaNetworks.Sphere.Surface
end

/-! # Ordered sums of insertion tables -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface

open Finset
variable {F X T : Type} [Field F] {r t : ℕ} (P : ℕ) (x : X)

theorem batch_append (us vs : List (Station F r t T X)) (test : Test F r t) :
    batch P x (us ++ vs) test = batch P x us (fun a b =>
      batch P x vs (fun a' b' => test (a ++ a') (b ++ b'))) := by
  induction us generalizing test with
  | nil => rfl
  | cons u us ih =>
    simp only [List.cons_append, batch, ih, List.append_assoc]

private theorem sum_tail {n : ℕ} (Y : Fin (n + 1) → Type) [∀ i, Fintype (Y i)]
    (g : (∀ i, Y i) → F) :
    ∑ x, g x = ∑ y : Y 0, ∑ z : (i : Fin n) → Y i.succ, g (Fin.cons y z) := by
  rw [← (Fin.consEquiv Y).sum_comp, Fintype.sum_prod_type]
  rfl

theorem batch_ofFn {n : ℕ} (s : Fin n → Station F r t T X) (test : Test F r t) :
    batch P x (List.ofFn s) test =
      ∑ a : (i : Fin n) → Level r (s i).a, ∑ b : (i : Fin n) → Level t (s i).b,
        (∏ i, (s i).table x (a i) (b i)) *
          test ((List.finRange n).flatMap fun i => modes ((s i).pos ^ P) (a i).val)
            ((List.finRange n).flatMap fun i => modes (s i).pos (b i).val) := by
  induction n generalizing test with
  | zero => simp [batch]
  | succ n ih =>
    rw [List.ofFn_succ, batch, sum_tail]
    apply sum_congr rfl
    intro a _
    simp_rw [sum_tail (fun i => Level t (s i).b)]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [ih, mul_sum]
    simp only [mul_sum, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.finRange_succ, List.flatMap_cons, List.flatMap_map, mul_assoc]

end Unification.OmegaNetworks.Sphere.Surface
end

/-!
# Replacing local forms in a closed contraction

Sum over all assignments away from the chosen seam first. The energy
of that seam may change in each summand of the local identity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface
open Finset Function
open scoped Classical

variable {V E I F : Type} [Field F] [Fintype V] [Fintype E] [Fintype I] {r : ℕ}

def contractGraph (f : V → (E → Wedge r) → F) (d : E → ℕ) : F :=
  ∑ a : ∀ e, Level r (d e), ∏ v, f v (fun e => (a e).val)

theorem contractGraph_replace (f : V → (E → Wedge r) → F) (d : E → ℕ)
    (v : V) (W : I → F) (g : I → (E → Wedge r) → F)
    (step : ∀ h, (∀ e, energy (h e).val = d e) → f v h = ∑ i, W i * g i h) :
    contractGraph f d = ∑ i, W i * contractGraph (update f v (g i)) d := by
  unfold contractGraph
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  let h := fun e => (a e).val
  change (∏ k, f k h) = ∑ i, W i * ∏ k, update f v (g i) k h
  rw [← mul_prod_erase _ _ (mem_univ v), step h (fun e => (a e).property), sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ v), update_self, mul_assoc]
  congr 2
  exact prod_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]

private abbrev Rest (r : ℕ) (d : E → ℕ) (e : E) :=
  (j : {j // j ≠ e}) → Level r (d j.val)

private def emptyState (r : ℕ) : Wedge r := ⟨[], by simp⟩

private def fill {d : E → ℕ} {e : E} (a : Rest r d e) (j : E) : Wedge r :=
  if hj : j = e then emptyState r else (a ⟨j, hj⟩).val

omit [Fintype E] in
private theorem fill_energy {d : E → ℕ} {e : E} (a : Rest r d e) (j : E) (hj : j ≠ e) :
    energy (fill a j).val = d j := by
  simpa only [fill, dite_eq_right hj] using (a ⟨j, hj⟩).property

private def assemble (d : E → ℕ) (e : E) (n : ℕ) :
    Rest r d e × Level r n ≃ ((j : E) → Level r (update d e n j)) where
  toFun a j := ⟨update (fill a.1) e a.2.val j, by
    by_cases he : j = e
    · subst j; simpa only [update_self] using a.2.property
    · rw [update_of_ne he, update_of_ne he]; exact fill_energy a.1 j he⟩
  invFun a := (fun j => ⟨(a j.val).val, by simpa [j.property] using (a j.val).property⟩,
    ⟨(a e).val, by simpa using (a e).property⟩)
  left_inv a := by
    apply Prod.ext
    · funext j
      apply Subtype.ext
      simp [fill, j.property]
    · apply Subtype.ext; simp
  right_inv a := by
    funext j
    apply Subtype.ext
    by_cases he : j = e
    · subst j; simp
    · simp [fill, he]

/-- Local identities on an internal edge can be inserted into the full
contraction. All other vertices must ignore that edge. -/
theorem contractGraph_seam (f : V → (E → Wedge r) → F) (d : E → ℕ)
    (u v : V) (huv : u ≠ v) (e : E)
    (other : ∀ z, z ≠ u → z ≠ v → ∀ h a, f z (update h e a) = f z h)
    (W : I → F) (d' : I → ℕ) (g k : I → (E → Wedge r) → F)
    (step : ∀ h, (∀ j, j ≠ e → energy (h j).val = d j) →
      (∑ a : Level r (d e), f u (update h e a.val) * f v (update h e a.val)) =
        ∑ i, W i * ∑ b : Level r (d' i), g i (update h e b.val) * k i (update h e b.val)) :
    contractGraph f d =
      ∑ i, W i * contractGraph (update (update f u (g i)) v (k i)) (update d e (d' i)) := by
  let rem (h : E → Wedge r) := ∏ z ∈ (univ.erase u).erase v, f z h
  have expand (p q : (E → Wedge r) → F) (n : ℕ) :
      contractGraph (update (update f u p) v q) (update d e n) =
        ∑ t : Rest r d e, rem (fill t) *
          ∑ a : Level r n, p (update (fill t) e a.val) * q (update (fill t) e a.val) := by
    rw [contractGraph, ← (assemble (r := r) d e n).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    let h := update (fill t) e a.val
    change (∏ z, update (update f u p) v q z h) = rem (fill t) * (p h * q h)
    rw [← prod_erase_mul _ _ (mem_univ u), ← prod_erase_mul _ _ (mem_erase.mpr ⟨huv.symm, mem_univ _⟩),
      update_of_ne huv, update_self, update_self, mul_assoc, mul_comm (q h)]
    congr 1
    refine prod_congr rfl fun z hz => ?_
    have hv := ne_of_mem_erase hz
    have hu := ne_of_mem_erase (mem_of_mem_erase hz)
    rw [update_of_ne hv, update_of_ne hu]
    exact other z hu hv _ _
  have first := expand (f u) (f v) (d e)
  simp only [update_eq_self] at first
  rw [first]
  simp_rw [expand, step _ (fill_energy _), mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

end Unification.OmegaNetworks.Sphere.Surface
end

section
/-! # Renaming stations and pulling back their ordinary parameters -/

namespace Unification.OmegaNetworks.Sphere.Surface

variable {F T L X Y E : Type} [Field F] {r t P : ℕ}

def Station.pull (u : Station F r t T X) (π : Y → X) (tag : T → L) : Station F r t L Y :=
  ⟨u.pos, u.a, u.b, tag u.label, fun y => u.table (π y)⟩

def Cell.pull (c : Cell F r t T E X) (π : Y → X) (tag : T → L) : Cell F r t L E Y :=
  ⟨c.ports, c.stations.map (Station.pull · π tag)⟩

theorem batch_pull (x : Y) (u : List (Station F r t T X)) (π : Y → X) (f : Test F r t)
    (tag : T → L) :
    batch P x (u.map (Station.pull · π tag)) f = batch P (π x) u f := by
  induction u generalizing f with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, batch, ih]; rfl

theorem Cell.test_pull (x : Y) (c : Cell F r t T E X) (h : E → Wedge r)
    (π : Y → X) (f : Test F r t) (tag : T → L) :
    (c.pull π tag).test P x h f = c.test P (π x) h f := batch_pull _ _ _ _ _

theorem Cell.eval_pull (x : Y) (c : Cell F r t T E X) (h : E → Wedge r)
    (π : Y → X) (tag : T → L) :
    (c.pull π tag).eval P x h = c.eval P (π x) h := batch_pull _ _ _ _ _

omit [Field F] in
theorem Cell.pull_id (c : Cell F r t T E X) : c.pull id id = c := by
  unfold pull
  rw [show (fun s : Station F r t T X => s.pull id id) = id from rfl, List.map_id]

end Unification.OmegaNetworks.Sphere.Surface
end

/-!
# Making all insertion states explicit

First-sphere labels include seams as well as station legs. Seam ends
can occur at different positions, but always read the same wedge.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Finset Surface Classical

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {r t : ℕ}
  (C : V → Surface.Cell F r t T E X)

abbrev Place := Σ v, Fin (C v).stations.length

def item (i : Place C) := (C i.1).stations.get i.2

abbrev First := E ⊕ Place C
abbrev Marked := (E × F) ⊕ Place C

def source : Marked C → First C := Sum.elim (.inl ∘ Prod.fst) .inr

def firstEnergy (d : E → ℕ) : First C → ℕ := Sum.elim d (fun i => (item C i).a)
def secondEnergy (i : Place C) := (item C i).b

def secondPoint (i : Place C) := (item C i).pos
def firstPoint (P : ℕ) (i : Marked C) := Sum.elim Prod.snd (secondPoint C) i ^ P

def secondList (v : V) : List (Place C) :=
  (List.finRange (C v).stations.length).map (fun i => ⟨v, i⟩)
def firstList (v : V) : List (Marked C) :=
  (secondList C v).map .inr ++ (C v).ports.map .inl

abbrev Family (r : ℕ) {I : Type} (e : I → ℕ) := ∀ i, Level r (e i)

def read {I : Type} {r : ℕ} (z : I → F) (s : I → Wedge r) (l : List I) : F :=
  wick fieldKernel (l.flatMap fun i => modes (z i) (s i))

def factors (P : ℕ) (d : E → ℕ) (x : X)
    (a : Family r (firstEnergy C d)) (b : Family t (secondEnergy C)) : F :=
  (∏ i, (item C i).table x (a (.inr i)) (b i)) *
    (∏ v, read (firstPoint C P) (fun i => (a (source C i)).val) (firstList C v)) *
      ∏ v, read (secondPoint C) (fun i => (b i).val) (secondList C v)

private abbrev SA (v : V) := ∀ i, Level r ((C v).stations.get i).a
private abbrev SB (v : V) := ∀ i, Level t ((C v).stations.get i).b

private def term (P : ℕ) (x : X) (h : E → Wedge r) (v : V) (a : SA C v) (b : SB C v) :=
  (∏ i, ((C v).stations.get i).table x (a i) (b i)) *
    forms (((List.finRange _).flatMap fun i => modes (((C v).stations.get i).pos ^ P) (a i).val) ++
        ends P h (C v).ports)
      ((List.finRange _).flatMap fun i => modes ((C v).stations.get i).pos (b i).val)

omit [Fintype E] [Fintype V] in
private theorem expand_cell (P : ℕ) (x : X) (h : E → Wedge r) (v : V) :
    (C v).eval P x h = ∑ a : SA C v, ∑ b : SB C v, term C P x h v a b := by
  have he := batch_ofFn P x (C v).stations.get
    (fun l m => forms (l ++ ends P h (C v).ports) m)
  rw [List.ofFn_get] at he
  exact he

private def splitFirst (d : E → ℕ) : Family r (firstEnergy C d) ≃ Family r d × (∀ v, SA C v) :=
  (Equiv.sumPiEquivProdPi _).trans ((Equiv.refl _).prodCongr
    (Equiv.piCurry fun v i => Level r ((C v).stations.get i).a))

private def splitSecond : Family t (secondEnergy C) ≃ (∀ v, SB C v) :=
  Equiv.piCurry fun v i => Level t ((C v).stations.get i).b

omit [Fintype E] in
private theorem factors_eq (P : ℕ) (d : E → ℕ) (x : X)
    (a : Family r (firstEnergy C d)) (b : Family t (secondEnergy C)) :
    factors C P d x a b = ∏ v, term C P x (fun e => (a (.inl e)).val) v
      (fun i => a (.inr ⟨v, i⟩)) (fun i => b ⟨v, i⟩) := by
  unfold factors
  rw [Fintype.prod_sigma, mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  simp [term, read, firstPoint, firstList, secondPoint, secondList, source, item,
    Surface.ends, forms, List.flatMap_map, Function.comp_def]

theorem eval_factors (P : ℕ) (d : E → ℕ) (x : X) :
    Surface.eval P C d x = ∑ a, ∑ b, factors C P d x a b := by
  let f (p : Family r d × (∀ v, SA C v)) (b : ∀ v, SB C v) :=
    ∏ v, term C P x (fun e => (p.1 e).val) v (p.2 v) (b v)
  have he (a b) : factors C P d x a b = f (splitFirst C d a) (splitSecond C b) :=
    factors_eq C P d x a b
  simp only [he, (splitSecond C).sum_comp]
  rw [(splitFirst C d).sum_comp (fun p => ∑ b, f p b), Fintype.sum_prod_type]
  unfold Surface.eval f
  simp only [expand_cell, Fintype.prod_sum]

end Unification.OmegaNetworks.Sphere.Layout
end

/-! Outer branching on the energy of each chunk of every leg. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Finset Classical

abbrev Shapes (M : ℕ) {I : Type} (e : I → ℕ) := ∀ i, Chunk.Shape M (e i)
abbrev Block (d : ℕ) {I : Type} {M : ℕ} {e : I → ℕ} (p : Shapes M e) := ∀ i, Chunk.Cells d (p i)

def families {I : Type} (M d : ℕ) (e : I → ℕ) :
    (Σ p : Shapes M e, Block d p) ≃ Family (M * d) e :=
  (show (Σ p : Shapes M e, Block d p) ≃ (∀ i, Σ b : Chunk.Shape M (e i), Chunk.Cells d b) from
    { toFun := fun a i => ⟨a.1 i, a.2 i⟩
      invFun := fun x => ⟨fun i => (x i).1, fun i => (x i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (Equiv.piCongrRight fun i => Chunk.states M d (e i))

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  (C : V → Surface.Cell F (M * r) (M * t) T E X) (d : E → ℕ)

abbrev Profile := Shapes M (firstEnergy C d) × Shapes M (secondEnergy C)

namespace Profile
variable {C d} (p : Profile C d)

abbrev AState := Block r p.1
abbrev BState := Block t p.2

def joinA (s : p.AState) : Family (M * r) (firstEnergy C d) := families M r _ ⟨p.1, s⟩
def joinB (s : p.BState) : Family (M * t) (secondEnergy C) := families M t _ ⟨p.2, s⟩

def value (P : ℕ) (x : X) :=
  ∑ s : p.AState, ∑ t : p.BState, factors C P d x (p.joinA s) (p.joinB t)

end Profile

theorem eval_shapes (P : ℕ) (x : X) : Surface.eval P C d x = ∑ p : Profile C d, p.value P x := by
  rw [eval_factors, Fintype.sum_prod_type, ← (families M r (firstEnergy C d)).sum_comp,
    Fintype.sum_sigma]
  apply sum_congr rfl
  intro p _
  simp_rw [← (families M t (secondEnergy C)).sum_comp, Fintype.sum_sigma]
  rw [sum_comm]
  rfl

end Unification.OmegaNetworks.Sphere.Layout
end

/-! # Number of public chunk-energy choices -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Classical Finset

private theorem card_shapes {I : Type} [Fintype I] [DecidableEq I] (M L : ℕ)
    (e : I → ℕ) (he : ∀ i, e i ≤ L) :
    Fintype.card (Shapes M e) ≤ (L + 1) ^ (M * Fintype.card I) := by
  let f (p : Shapes M e) (i : I) (j : Fin M) : Fin (L + 1) :=
    Fin.castLE (Nat.succ_le_succ (he i)) ((p i).val j)
  have hinj : Function.Injective f := by
    intro p q h
    funext i
    apply Subtype.ext
    funext j
    apply Fin.ext
    exact congrArg (fun a => (a i j).val) h
  simpa [Fintype.card_fun, pow_mul] using Fintype.card_le_of_injective f hinj

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  (C : V → Surface.Cell F (M * r) (M * t) T E X) (d : E → ℕ)

omit [Field F] in
theorem card_profile (L : ℕ) (hd : ∀ i, d i ≤ L)
    (ha : ∀ i, (item C i).a ≤ L) (hb : ∀ i, (item C i).b ≤ L) :
    Fintype.card (Profile C d) ≤ (L + 1) ^ (M * (Fintype.card E + 2 * Fintype.card (Place C))) := by
  have h₁ := card_shapes M L (firstEnergy C d) (by rintro (i|i); exact hd i; exact ha i)
  have h₂ := card_shapes M L (secondEnergy C) hb
  have he := Nat.mul_le_mul h₁ h₂
  rw [← pow_add, Fintype.card_sum] at he
  rw [Fintype.card_prod]
  convert he using 1
  congr 1
  ring

end Unification.OmegaNetworks.Sphere.Layout
end
