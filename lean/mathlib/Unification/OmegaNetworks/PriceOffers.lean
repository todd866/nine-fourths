-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceModels
import Unification.OmegaNetworks.PricePartitions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # A connected wire graph supplies a common binary label -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor

variable (K : Type) [Field K] {S I : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype I]

theorem connected (A B : I → S)
    (h : ∀ U : Finset S, U.Nonempty → U ≠ Finset.univ → ∃ i, A i ∈ U ∧ B i ∉ U) :
    (2 : Tensor K S) ≤ ∏ i, wire K (A i) (B i) 2 := by
  classical
  let P (U : Finset S) := U.Nonempty ∧ ∃ E : Finset I,
    (∀ i ∈ E, B i ∈ U) ∧ shared K U 2 ≤ ∏ i ∈ E, wire K (A i) (B i) 2
  have hi : ∃ U, P U := by
    let a := Classical.arbitrary S
    refine ⟨{a}, by simp, ∅, by simp, ?_⟩
    rw [show shared K {a} 2 = 1 by simpa [wire] using wire_self K a (n := 2) (by decide), Finset.prod_empty]
    exact le_rfl
  obtain ⟨U, ⟨hne, E, hE, hU⟩, hmax⟩ := Set.Finite.exists_maximal (Set.toFinite {U | P U}) hi
  have hu : U = Finset.univ := by
    by_contra hu
    obtain ⟨i, ha, hb⟩ := h U hne hu
    have fresh : i ∉ E := fun hk => hb (hE i hk)
    have ext : P (insert (B i) U) := by
      refine ⟨by simp, insert i E, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp
        · exact Finset.mem_insert_of_mem (hE _ hj)
      · rw [Finset.prod_insert fresh]
        have step := shared_join K (U := {A i, B i}) (by simp) ha 2
        rw [show ({A i, B i} : Finset S) ∪ U = insert (B i) U by simp [ha]] at step
        exact step.trans (mul_le_mul_left _ _ _ hU)
    exact hb (hmax ext (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  rw [hu, shared_all, Nat.cast_ofNat] at hU
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => mul_le_mul_left a b c h⟩
  exact hU.trans (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
    (fun _ _ _ => one_le_wire K _ _ (by decide)))

end Unification.OmegaNetworks.Compression.Spectral.Tensor
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

def price (μ a z : ℝ) : ℝ := min a (z / μ)

variable {μ a y z : ℝ}

theorem price_le : price μ a z ≤ a := min_le_left _ _

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Local tensor substitution rates

Strict comparisons can first be made with a separate rational rate at
each spectral point. A finite subcover and a common denominator replace
all these rates by integer powers with the same number of demands.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open scoped NNReal

private theorem round_rate {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hp : 0 ≤ p) (h : a * p < b * q) :
    ∃ d n : ℕ, 0 < d ∧ (d : ℝ) * a < n * b ∧ (n : ℝ) * p < d * q := by
  have gap : 0 < q - a / b * p := by
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hb, mul_comm q]
    exact h
  obtain ⟨d, hd⟩ := exists_nat_gt (p / (q - a / b * p))
  have hd0 : 0 < d := Nat.cast_pos.mp ((div_nonneg hp gap.le).trans_lt hd)
  rw [div_lt_iff₀ gap] at hd
  let n := ⌊(d : ℝ) * (a / b)⌋₊ + 1
  refine ⟨d, n, hd0, ?_, ?_⟩
  · rw [← div_lt_iff₀ hb, mul_div_assoc]
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((d : ℝ) * (a / b))
  · have hn : (n : ℝ) ≤ (d : ℝ) * (a / b) + 1 := by
      simp only [n, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (by positivity)) _
    calc
      _ ≤ ((d : ℝ) * (a / b) + 1) * p := mul_le_mul_of_nonneg_right hn hp
      _ < _ := by linarith

open Spectral

variable {K S I : Type} [Field K] [Fintype S]

private structure Offer (price : I → ℝ) (L : ℝ) where
  good : I
  demand : ℕ
  supply : ℕ
  positive : 0 < demand
  cheaper : (supply : ℝ) * price good < (demand : ℝ) * L

/-- The supplies can be raised to powers strictly cheaper than a common
power of the demand, yet at each spectral point some supply is worth more. -/
theorem finite_offers (D : Tensor K S) (T : I → Tensor K S)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {L : ℝ}
    (hD : 1 ≤ D)
    (gap : ∀ v : Tensor K S →+* ℝ≥0, Monotone v →
      ∃ i, 1 < v (T i) ∧ Real.log (v D) * p i < Real.log (v (T i)) * L) :
    ∃ (J : Type) (_ : Fintype J) (b : ℕ) (t : J → I) (n : J → ℕ),
      0 < b ∧ (∀ j, (n j : ℝ) * p (t j) < (b : ℝ) * L) ∧
      ∀ v : Tensor K S →+* ℝ≥0, Monotone v → ∃ j, v D ^ b < v (T (t j)) ^ n j := by
  classical
  let U (o : Offer p L) : Set (Tensor K S → ℝ≥0) :=
    {v | v (D ^ o.demand) < v (T o.good ^ o.supply)}
  have ho (o) : IsOpen (U o) := isOpen_lt (continuous_apply _) (continuous_apply _)
  have hu : Spectrum.points (Tensor K S) ⊆ ⋃ o, U o := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, hi, hg⟩ := gap v hv
    have hd' : (1 : ℝ) ≤ v D := by exact_mod_cast (show 1 ≤ v D by simpa using hv hD)
    have hi' : (1 : ℝ) < v (T i) := hi
    obtain ⟨d, n, hd, hdn, hc⟩ :=
      round_rate (Real.log_nonneg hd') (Real.log_pos hi') (hp i) hg
    refine Set.mem_iUnion.mpr ⟨⟨i, d, n, hd, hc⟩, ?_⟩
    change v (D ^ d) < v (T i ^ n)
    rw [map_pow, map_pow, ← NNReal.coe_lt_coe, NNReal.coe_pow, NNReal.coe_pow,
      ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact hdn
  obtain ⟨s, hs⟩ := (Spectrum.compact_points Tensor.exists_bound).elim_finite_subcover U ho hu
  let b := ∏ o ∈ s, o.demand
  have hb : 0 < b := Finset.prod_pos fun o _ => o.positive
  have each (j : s) : ∃ m, b = j.val.demand * m :=
    Finset.dvd_prod_of_mem (fun o => o.demand) j.property
  choose m hm using each
  have hm0 (j : s) : 0 < m j := by rw [hm j] at hb; exact Nat.pos_of_mul_pos_left hb
  refine ⟨s, inferInstance, b, fun j => j.val.good, fun j => j.val.supply * m j,
    hb, fun j => ?_, fun v hv => ?_⟩
  · rw [hm j, Nat.cast_mul, Nat.cast_mul, mul_right_comm, mul_right_comm _ (m j : ℝ)]
    exact mul_lt_mul_of_pos_right j.val.cheaper (Nat.cast_pos.mpr (hm0 j))
  · obtain ⟨o, hos, hov⟩ := Set.mem_iUnion₂.mp (hs ⟨v, hv, rfl⟩)
    change v (D ^ o.demand) < v (T o.good ^ o.supply) at hov
    rw [map_pow, map_pow] at hov
    let j : s := ⟨o, hos⟩
    refine ⟨j, ?_⟩
    rw [hm j, pow_mul, pow_mul]
    exact pow_lt_pow_left₀ hov zero_le (hm0 j).ne'

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# A failed price test gives a strict spectral margin

Rescale each positive demand value to the total proposed price. Unless a
supply then exceeds its cap, every demand must be at its cap, contradicting
the failed test. A positive-price link handles zero demand values.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Spectral
open scoped NNReal

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S]

/-- A spectral test with demand coordinates marked for equality. -/
def Consistent (T : I → Tensor K S) (p : I → ℝ) (s : Finset I) : Prop :=
  ∃ (d : ℝ) (v : Tensor K S →+* ℝ), 0 ≤ d ∧ Monotone v ∧
    (∀ i, Tensor.values d v (T i) ≤ p i) ∧ ∀ i ∈ s, Tensor.values d v (T i) = p i

private theorem prod_unit_le (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0) (s : Finset I) :
    1 ≤ ∏ i ∈ s, T i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine (Tensor.one_le _ (hT i)).trans ?_
    have hh := Tensor.mul_le_mul_left _ _ (T i) ih
    rw [mul_one] at hh
    exact hh

theorem failed_offers (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (s : Finset I) (hL : 0 < ∑ i ∈ s, p i)
    (hpos : ∀ v : Tensor K S →+* ℝ, Monotone v → ∃ i, 1 < v (T i))
    (hfail : ¬ Consistent T p s) :
    ∃ (J : Type) (_ : Fintype J) (b : ℕ) (t : J → I) (n : J → ℕ),
      0 < b ∧ (∀ j, (n j : ℝ) * p (t j) < (b : ℝ) * (∑ i ∈ s, p i)) ∧
      ∀ v : Tensor K S →+* ℝ≥0, Monotone v →
        ∃ j, v (∏ i ∈ s, T i) ^ b < v (T (t j)) ^ n j := by
  classical
  let D := ∏ i ∈ s, T i
  let L := ∑ i ∈ s, p i
  have hD := prod_unit_le T hT s
  apply finite_offers D T p hp hD
  intro v hv
  let f := NNReal.toRealHom.comp v
  have hf : Monotone f := hv
  change ∃ i, (1 : ℝ) < f (T i) ∧ Real.log (f D) * p i < Real.log (f (T i)) * L
  have hD0 : 0 ≤ Real.log (f D) := Real.log_nonneg (by simpa only [map_one] using hf hD)
  rcases hD0.eq_or_lt with he | hg
  · obtain ⟨i, hi⟩ := hpos f hf
    exact ⟨i, hi, by rw [← he, zero_mul]; exact mul_pos (Real.log_pos hi) hL⟩
  let d := (L / Real.log (f D)) * Real.log 2
  have hd : 0 < d := mul_pos (div_pos hL hg) (Real.log_pos (by norm_num))
  have value i : Tensor.values d f (T i) = Real.log (f (T i)) * L / Real.log (f D) := by
    unfold Tensor.values d
    field_simp
  have ht i : 1 ≤ f (T i) := Tensor.value_one_le hf (hT i)
  have total : ∑ i ∈ s, Tensor.values d f (T i) = ∑ i ∈ s, p i := by
    simp only [value, div_eq_mul_inv, ← Finset.sum_mul]
    rw [← Real.log_prod (fun i _ => (zero_lt_one.trans_le (ht i)).ne'), ← map_prod]
    rw [← div_eq_mul_inv]
    exact mul_div_cancel_left₀ _ hg.ne'
  have bad : ¬ ∀ i, Tensor.values d f (T i) ≤ p i := by
    intro hall
    exact hfail ⟨d, f, hd.le, hf, hall,
      (Finset.sum_eq_sum_iff_of_le (fun i _ => hall i)).mp total⟩
  push Not at bad
  obtain ⟨i, hi⟩ := bad
  rw [value, lt_div_iff₀ hg, mul_comm (p i)] at hi
  have hlog : 0 < Real.log (f (T i)) :=
    pos_of_mul_pos_left ((mul_nonneg hg.le (hp i)).trans_lt hi) hL.le
  exact ⟨i, (Real.log_pos_iff (zero_lt_one.trans_le (ht i)).le).mp hlog, hi⟩

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Counting and pricing stock

Stocks are counts indexed by commodity. Collecting a list of orders by
commodity changes neither its tensor product nor the total price.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.Stock

open Finset

variable {I J : Type} {S : Type*} [Fintype I] [Fintype J] [CommMonoid S]

def bundle (T : I → S) (z : I → ℕ) : S := ∏ i, T i ^ z i

def total (p : I → ℝ) (z : I → ℕ) : ℝ := ∑ i, (z i : ℝ) * p i

def collect [DecidableEq I] (g : J → I) (n : J → ℕ) (i : I) : ℕ :=
  ∑ j ∈ univ.filter (fun j => g j = i), n j

theorem bundle_add (T : I → S) (x y : I → ℕ) :
    bundle T (fun i => x i + y i) = bundle T x * bundle T y := by
  simp only [bundle, pow_add, prod_mul_distrib]

theorem total_add (p : I → ℝ) (x y : I → ℕ) :
    total p (fun i => x i + y i) = total p x + total p y := by
  simp only [total, Nat.cast_add, add_mul, sum_add_distrib]

theorem bundle_sum (T : I → S) (z : J → I → ℕ) (n : J → ℕ) :
    bundle T (fun i => ∑ j, z j i * n j) = ∏ j, bundle T (z j) ^ n j := by
  simp only [bundle, ← prod_pow_eq_pow_sum, pow_mul, ← prod_pow]
  exact prod_comm

theorem total_sum (p : I → ℝ) (z : J → I → ℕ) (n : J → ℕ) :
    total p (fun i => ∑ j, z j i * n j) = ∑ j, total p (z j) * n j := by
  simp only [total, Nat.cast_sum, Nat.cast_mul, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

variable [DecidableEq I]

theorem bundle_collect (T : I → S) (g : J → I) (n : J → ℕ) :
    bundle T (collect g n) = bundle (T ∘ g) n := by
  rw [bundle, bundle, ← prod_fiberwise univ g]
  apply prod_congr rfl
  intro i _
  rw [collect, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]

theorem total_collect (p : I → ℝ) (g : J → I) (n : J → ℕ) :
    total p (collect g n) = total (p ∘ g) n := by
  rw [total, total, ← sum_fiberwise univ g]
  apply sum_congr rfl
  intro i _
  rw [collect, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]

def copies (u : Finset I) (n : ℕ) (i : I) : ℕ := if i ∈ u then n else 0

theorem bundle_copies (T : I → S) (u : Finset I) (n : ℕ) :
    bundle T (copies u n) = (∏ i ∈ u, T i) ^ n := by
  simp [bundle, copies, apply_ite, prod_pow]

theorem total_copies (p : I → ℝ) (u : Finset I) (n : ℕ) :
    total p (copies u n) = n * ∑ i ∈ u, p i := by
  simp [total, copies, apply_ite, ite_mul, mul_sum]

end Unification.OmegaNetworks.Compression.Routing.Stock
end

/-!
# Local substitutions including selector cost

The alphabet of offers stays fixed as the common rate is multiplied.
The constant from strict spectral comparison is absorbed later, by
repeating the entire construction. Even a unary selector for each
letter then fits in the strict margin.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open Spectral
open scoped NNReal

variable {K S I J : Type} [Field K] [Fintype S] [Nonempty S]

/-- A direct sum of words in supplies restricts to a block of demands.
A selector chooses a summand. Its transmission costs at most `H` per bit. -/
structure Replacement (D : Tensor K S) (T : I → Tensor K S)
    (p : I → ℝ) (L H : ℝ) where
  block : ℕ
  positive : 0 < block
  letter : Type
  [finiteLetter : Fintype letter]
  length : ℕ
  bits : ℕ
  fits : Fintype.card letter ≤ 2 ^ bits
  good : letter → Fin length → I
  count : letter → Fin length → ℕ
  cheaper : ∀ j, (∑ i, (count j i : ℝ) * p (good j i)) + bits * H < block * L
  covers : D ^ block ≤ ∑ j, ∏ i, T (good j i) ^ count j i

attribute [instance] Replacement.finiteLetter

private theorem scale_margin [Fintype J] (g : J → ℝ) (hg : ∀ j, 0 < g j) (H : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ j, H < g j * k := by
  choose a ha using fun j => exists_nat_gt (H / g j)
  refine ⟨(∑ j, a j) + 1, Nat.zero_lt_succ _, fun j => ?_⟩
  rw [mul_comm, ← div_lt_iff₀ (hg j)]
  apply (ha j).trans_le
  exact_mod_cast (Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
    (Finset.mem_univ j)).trans (Nat.le_succ _)

omit [Nonempty S] in
private theorem expand_word [Fintype J] (V : J → Tensor K S) (C r : ℕ) :
    (C : Tensor K S) * (∑ j, V j) ^ r =
      ∑ j : Fin C × (Fin r → J), ∏ i, V (j.2 i) := by
  simp only [Fintype.sum_prod_type, ← Fintype.sum_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem replace_aux [Fintype J] (D : Tensor K S) (T : I → Tensor K S)
    (p : I → ℝ) (L H : ℝ) (t : J → I) (n : J → ℕ) (b : ℕ) (hb : 0 < b)
    (hmargin : ∀ j, (n j : ℝ) * p (t j) < (b : ℝ) * L)
    (hspec : ∀ v : Tensor K S →+* ℝ≥0, Monotone v → ∃ j, v D ^ b < v (T (t j)) ^ n j)
    (hunit : ∃ j, n j = 0) : Nonempty (Replacement D T p L H) := by
  classical
  let m := Fintype.card J
  obtain ⟨k, hk, hg⟩ := scale_margin (fun j => (b : ℝ) * L - n j * p (t j))
    (fun j => sub_pos.mpr (hmargin j)) (m * H + 1)
  let V j := T (t j) ^ (n j * k)
  have hn : (∑ j, V j) ≠ 0 := by
    obtain ⟨j, hj⟩ := hunit
    have hv : V j = 1 := by simp [V, hj]
    have hs : 1 ≤ ∑ i, V i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hv]
      have h := Tensor.add_le_add_right 0 (∑ i ∈ Finset.univ.erase j, V i) 1 (Tensor.zero_le _)
      rw [zero_add] at h
      exact h
    intro h
    rw [h] at hs
    exact one_ne_zero (le_antisymm hs (Tensor.zero_le _))
  have hstrict (v : Tensor K S →+* ℝ≥0) (hv : Monotone v) :
      v (D ^ (b * k)) < v (∑ j, V j) := by
    obtain ⟨j, hj⟩ := hspec v hv
    rw [map_sum, map_pow, pow_mul]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
    simp only [V, map_pow, pow_mul]
    exact pow_lt_pow_left₀ hj zero_le hk.ne'
  obtain ⟨C, hC⟩ := Spectrum.strictComparison Tensor.add_le_add_right Tensor.mul_le_mul_left
    Tensor.zero_le Tensor.one_le Tensor.exists_bound hn hstrict
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 ((C : ℝ) * H))
  have hr0 : 0 < r := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hr)
  let W := Fin C × (Fin r → J)
  refine ⟨{ block := b * k * r, positive := by positivity, letter := W, length := r, bits := C + m * r
            fits := ?_, good := fun j i => t (j.2 i), count := fun j i => n (j.2 i) * k,
            cheaper := ?_, covers := ?_ }⟩
  · simp only [W, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le r)
  · intro j
    have hs : (∑ i : Fin r, ((n (j.2 i) * k : ℕ) : ℝ) * p (t (j.2 i))) ≤
        ∑ _ : Fin r, ((b : ℝ) * k * L - (m * H + 1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Nat.cast_mul]
      linarith only [hg (j.2 i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    push_cast at hs ⊢
    linarith only [hs, (le_max_right _ _).trans_lt hr]
  · have he := hC r
    rw [← pow_mul, expand_word] at he
    exact he

/-- A failed test on one ball gives a local restriction at strictly lower
cost in every branch, including the cost of transmitting the selector. -/
theorem failed_replacement [Nonempty I]
    (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (s : Finset I) (hL : 0 < ∑ i ∈ s, p i)
    (hpos : ∀ v : Tensor K S →+* ℝ, Monotone v → ∃ i, 1 < v (T i))
    (hfail : ¬ Consistent T p s) (H : ℝ) :
    Nonempty (Replacement (∏ i ∈ s, T i) T p (∑ i ∈ s, p i) H) := by
  obtain ⟨J, _, b, t, n, hb, hc, hv⟩ := failed_offers T hT p hp s hL hpos hfail
  refine replace_aux _ _ _ _ _ (fun j : Option J => j.elim (Classical.arbitrary I) t)
    (fun j => j.elim 0 n) b hb ?_ ?_ ⟨none, rfl⟩
  · rintro (_ | j)
    · simpa using mul_pos (Nat.cast_pos.mpr hb) hL
    · exact hc j
  · intro v h
    obtain ⟨j, hj⟩ := hv v h
    exact ⟨some j, hj⟩

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# A finite menu of local substitutions

Prices may vary on a compact set. Only coordinates of positive price
are demanded. Strict bounds for the selected demands and all branches
persist on an open neighborhood of the original price vector.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open Spectral Set

variable {K S I : Type} [Field K] [Fintype S]

structure Proposal (T : I → Tensor K S) (H : ℝ) where
  demand : Finset I
  posted : I → ℝ
  move : Replacement (∏ i ∈ demand, T i) T posted (∑ i ∈ demand, posted i) H

variable {T : I → Tensor K S} {H : ℝ}

namespace Proposal

def cost (q : Proposal T H) (j : q.move.letter) (p : I → ℝ) : ℝ :=
  (∑ i, (q.move.count j i : ℝ) * p (q.move.good j i)) + q.move.bits * H

def Works (q : Proposal T H) (δ : ℝ) (p : I → ℝ) : Prop :=
  (∀ i ∈ q.demand, δ < p i) ∧ ∀ j, q.cost j p < q.move.block * ((∑ i ∈ q.demand, p i) - δ)

theorem Works.mono {q : Proposal T H} {δ ε : ℝ} {p : I → ℝ} (h : q.Works ε p)
    (hδε : δ ≤ ε) : q.Works δ p :=
  ⟨fun i hi => hδε.trans_lt (h.1 i hi), fun j => (h.2 j).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hδε _) (Nat.cast_nonneg _))⟩

private theorem open_works (q : Proposal T H) :
    IsOpen {x : ℝ × (I → ℝ) | q.Works x.1 x.2} := by
  simp only [Works, ofPred_and, ofPred_forall]
  apply IsOpen.inter
  · exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_fst ((continuous_apply i).comp continuous_snd)
  · refine isOpen_iInter_of_finite fun j => isOpen_lt ?_ (by fun_prop)
    unfold cost
    fun_prop

private theorem positive_margin (q : Proposal T H)
    (hp : ∀ i ∈ q.demand, 0 < q.posted i) : ∃ δ : ℝ, 0 < δ ∧ q.Works δ q.posted := by
  have ho : IsOpen {δ : ℝ | q.Works δ q.posted} :=
    q.open_works.preimage (continuous_id.prodMk continuous_const)
  have h0 : q.Works 0 q.posted := ⟨hp, fun j => by simpa [cost] using q.move.cheaper j⟩
  obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨δ / 2, half_pos hδ, hs ?_⟩
  simpa [Metric.mem_ball, abs_of_pos hδ] using half_lt_self hδ

end Proposal

theorem uniform_move_bound (menu : Finset (Proposal T H)) :
    ∃ C : ℕ, ∀ q ∈ menu, q.move.block ≤ C ∧ ∀ j, ∑ k, q.move.count j k ≤ C := by
  let size (q : Proposal T H) := q.move.block + ∑ j, ∑ k, q.move.count j k
  refine ⟨∑ q ∈ menu, size q, fun q hq => ?_⟩
  have h := Finset.single_le_sum (fun i _ => Nat.zero_le (size i)) hq
  refine ⟨(Nat.le_add_right _ _).trans h, fun j => ?_⟩
  exact (Finset.single_le_sum (f := fun i => ∑ k, q.move.count i k)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((Nat.le_add_left _ _).trans h)

variable [Nonempty S] [Nonempty I]

/-- At each failing price vector a uniform saving is possible, using
one of finitely many demand sets and restrictions. -/
theorem finite_menu (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0) (s : Finset I)
    (hpos : ∀ v : Tensor K S →+* ℝ, Monotone v → ∃ i, 1 < v (T i))
    (Q : Set (I → ℝ)) (hc : IsCompact Q) (hp : ∀ p ∈ Q, ∀ i, 0 ≤ p i)
    (hn : ∀ p ∈ Q, ∃ i ∈ s, 0 < p i) (hf : ∀ p ∈ Q, ¬ Consistent T p s) (H : ℝ) :
    ∃ menu : Finset (Proposal T H), ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Q, ∃ q ∈ menu, q.demand ⊆ s ∧ q.demand.Nonempty ∧ q.Works δ p := by
  classical
  let J := {q : Proposal T H // q.demand ⊆ s ∧ q.demand.Nonempty} × {δ : ℝ // 0 < δ}
  let U (j : J) := {p : I → ℝ | j.1.val.Works j.2 p}
  have ho (j : J) : IsOpen (U j) :=
    j.1.val.open_works.preimage (continuous_const.prodMk continuous_id)
  have hu : Q ⊆ ⋃ j, U j := by
    intro p h
    let t := s.filter fun i => 0 < p i
    have ht : t.Nonempty := by
      obtain ⟨i, hi, hpi⟩ := hn p h
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpi⟩⟩
    have ht' : ∀ i ∈ t, 0 < p i := fun i hi => (Finset.mem_filter.mp hi).2
    have bad : ¬ Consistent T p t := by
      rintro ⟨d, v, hd, hv, hcap, he⟩
      refine hf p h ⟨d, v, hd, hv, hcap, fun i hi => ?_⟩
      by_cases hpi : 0 < p i
      · exact he i (Finset.mem_filter.mpr ⟨hi, hpi⟩)
      · exact le_antisymm (hcap i) ((le_of_not_gt hpi).trans (Tensor.values_nonneg hd hv _))
    obtain ⟨R⟩ := failed_replacement T hT p (hp p h) t (Finset.sum_pos ht' ht) hpos bad H
    let q : Proposal T H := ⟨t, p, R⟩
    obtain ⟨δ, hδ, hq⟩ := q.positive_margin ht'
    exact mem_iUnion.mpr ⟨(⟨q, Finset.filter_subset _ _, ht⟩, ⟨δ, hδ⟩), hq⟩
  obtain ⟨u, h⟩ := hc.elim_finite_subcover U ho hu
  let v := insert 1 (u.image fun j => j.2.val)
  have hv : v.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨u.image (fun j => j.1.val), v.min' hv, ?_, fun p hp => ?_⟩
  · rcases Finset.mem_insert.mp (v.min'_mem hv) with he | he
    · rw [he]; exact zero_lt_one
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
      exact hj ▸ j.2.property
  · obtain ⟨j, hj, hh⟩ := mem_iUnion₂.mp (h hp)
    have hδ : j.2.val ∈ v := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)
    exact ⟨_, Finset.mem_image_of_mem _ hj, j.1.property.1, j.1.property.2,
      Proposal.Works.mono hh (v.min'_le _ hδ)⟩

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Local price tests with a tolerance

A near match is open in the posted prices, even with no scale bound.
On the compact remainder the finite menu gives a uniform improvement.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open Spectral Set

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] [Fintype I]

def NearPrices (T : I → Tensor K S) (s : Finset I) (ρ : ℝ) (p : I → ℝ) : Prop :=
  ∃ P, (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K S D) ∧
    (∀ i, P (T i) < p i + ρ) ∧ ∀ i ∈ s, |p i - P (T i)| < ρ

omit [Nonempty S] in
private theorem near_open (T : I → Tensor K S) (s : Finset I) (ρ : ℝ) :
    IsOpen {p | NearPrices T s ρ p} := by
  let J := {P // P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K S D}
  let U (j : J) := {p : I → ℝ | (∀ i, j.val (T i) < p i + ρ) ∧
    ∀ i ∈ s, |p i - j.val (T i)| < ρ}
  have he : {p | NearPrices T s ρ p} = ⋃ j, U j := by
    ext p
    rw [mem_iUnion]
    exact ⟨fun ⟨P, hP, h⟩ => ⟨⟨P, hP⟩, h⟩, fun ⟨j, h⟩ => ⟨j.val, j.property, h⟩⟩
  rw [he]
  refine isOpen_iUnion fun j => ?_
  simp only [U, ofPred_and, ofPred_forall]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_biInter_finset fun i _ => isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const)

theorem menu_dichotomy [Nonempty I] (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0)
    (s : Finset I) (hpos : ∀ v : Tensor K S →+* ℝ, Monotone v → ∃ i, 1 < v (T i))
    (a : I → ℝ) (H : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ menu : Finset (Proposal T H), ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Icc 0 a, NearPrices T s ρ p ∨
        ∃ q ∈ menu, q.demand ⊆ s ∧ q.demand.Nonempty ∧ q.Works δ p := by
  let Q := Icc 0 a ∩ {p | NearPrices T s ρ p}ᶜ
  have hc : IsCompact Q := isCompact_Icc.inter_right (near_open T s ρ).isClosed_compl
  have hp : ∀ p ∈ Q, ∀ i, 0 ≤ p i := fun _ h => h.1.1
  have hn (p) (h : p ∈ Q) : ∃ i ∈ s, 0 < p i := by
    by_contra! hz
    refine h.2 ⟨0, .inl rfl, fun i => add_pos_of_nonneg_of_pos (hp p h i) hρ, fun i hi => ?_⟩
    simpa [le_antisymm (hz i hi) (hp p h i)] using hρ
  have hf (p) (h : p ∈ Q) : ¬ Consistent T p s := by
    rintro ⟨d, v, hd, hv, hb, he⟩
    refine h.2 ⟨Tensor.values d v, .inr ⟨d, d, ⟨hd, le_rfl⟩, v, hv, rfl⟩,
      fun i => (hb i).trans_lt (lt_add_of_pos_right _ hρ), fun i hi => ?_⟩
    simpa [he i hi] using hρ
  obtain ⟨m, δ, hd, hm⟩ := finite_menu T hT s hpos Q hc hp hn hf H
  exact ⟨m, δ, hd, fun p hp => (em (NearPrices T s ρ p)).imp_right fun h => hm p ⟨hp, h⟩⟩

variable [DecidableEq S]

/-- A connected core cannot have zero length at every link: it would
transport the full diagonal to a single site at no cost. -/
theorem positive_link (c : S → S → Prop) (hc : ∀ x y, Relation.EqvGen c x y)
    (v : Tensor K S →+* ℝ) (hv : Monotone v) :
    ∃ x y, c x y ∧ 1 < v (Tensor.wire K x y 2) := by
  by_contra! hh
  have hz {x y : S} (h : Relation.EqvGen c x y) : Tensor.dist v x y = 0 := by
    induction h with
    | rel x y h =>
      have he : v (Tensor.wire K x y 2) = 1 := le_antisymm (hh x y h) (by
        simpa using hv (Tensor.one_le_wire K x y (n := 2) (by decide)))
      simp [Tensor.dist, he]
    | refl x => exact Tensor.dist_self _ _
    | symm x y _ ih => rw [Tensor.dist_comm, ih]
    | trans x y z _ _ ih ij =>
      exact le_antisymm (by simpa [ih, ij] using Tensor.dist_triangle v hv x y z)
        (Tensor.dist_nonneg v hv _ _)
  let x := Classical.arbitrary S
  have he := Tensor.price_place_eq v hv id (fun _ => x) (fun s => hz (hc s x))
    (Tensor.shared K Finset.univ 2)
  have h : (Finset.univ.image (fun _ : S => x)) = {x, x} := by ext t; simp [eq_comm]
  rw [Tensor.place_id, Tensor.place_shared, h, Tensor.shared_all] at he
  change v (2 : Tensor K S) = v (Tensor.wire K x x 2) at he
  rw [Tensor.wire_self K x (by decide), map_one, map_ofNat] at he
  norm_num at he

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Repeating a local substitution at a fixed inventory

Only the histogram remains in the outer sum. Sending a selector at
every repetition suffices to pay for all words with that histogram.
The outer alphabet grows polynomially in the repetition count.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open Finset Spectral Stock

def histograms (A : Type) [Fintype A] (m : ℕ) : Finset (A → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : A => range (m + 1))).filter (fun t => ∑ i, t i = m)

theorem mem_histograms {A : Type} [Fintype A] {m : ℕ} {t : A → ℕ} :
    t ∈ histograms A m ↔ ∑ i, t i = m := by
  classical
  rw [histograms, mem_filter]
  refine ⟨And.right, fun h => ⟨Fintype.mem_piFinset.mpr fun i => ?_, h⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le
    ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq h))

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S]

namespace Proposal

variable {T : I → Tensor K S} {H : ℝ} [DecidableEq I] (q : Proposal T H)

def orders (j : q.move.letter) : I → ℕ := collect (q.move.good j) (q.move.count j)

def output (u : Finset I) (m : ℕ) (h : q.move.letter → ℕ) (i : I) : ℕ :=
  copies u (q.move.bits * m) i + ∑ j, q.orders j i * h j

variable [Fintype I]

omit [Nonempty S] in
theorem batch_cost (u : Finset I) (p : I → ℝ) {δ : ℝ}
    (hw : q.Works δ p) (hu : ∑ i ∈ u, p i ≤ H)
    {m : ℕ} {h : q.move.letter → ℕ} (hh : h ∈ histograms q.move.letter m) :
    total p (q.output u m h) ≤ (q.move.block * m : ℕ) * ((∑ i ∈ q.demand, p i) - δ) := by
  have hh' : ∑ j, (h j : ℝ) = m := by exact_mod_cast mem_histograms.mp hh
  let v := (∑ i ∈ q.demand, p i) - δ
  have hj (j : q.move.letter) : total p (q.orders j) ≤ q.move.block * v - q.move.bits * H := by
    rw [orders, total_collect]
    exact (le_sub_iff_add_le).mpr (hw.2 j).le
  unfold output
  rw [total_add, total_copies, total_sum]
  calc
    _ ≤ (q.move.bits * m : ℕ) * H + ∑ j, (q.move.block * v - q.move.bits * H) * (h j : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
        (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hj j) (Nat.cast_nonneg _))
    _ = _ := by rw [← mul_sum, hh']; unfold v; push_cast; ring

end Proposal
end Unification.OmegaNetworks.Compression.Routing
end

/-! # An inventory change with an outcome-dependent supply -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

structure Intervention (I E : Type) where
  choice : Type
  [finiteChoice : Fintype choice]
  take : I → ℕ
  put : choice → I → ℕ
  core : choice → E → ℕ

attribute [instance] Intervention.finiteChoice

namespace Intervention

variable {I E : Type} (q : Intervention I E)

def next (z : I → ℕ) (j : q.choice) (i : I) := z i - q.take i + q.put j i

def cost [Fintype E] (j : q.choice) : ℕ := ∑ e, q.core j e

end Intervention
end Unification.OmegaNetworks.Compression.Routing
end

/-! # Posting a batch of local orders to a shared inventory -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open Spectral Stock Finset

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J]

namespace Intervention

/-- Linear saving for each outcome, and the per-commodity volume limit.
Only positive-price stock may be consumed. -/
def Efficient (q : Intervention I E) (p : I → ℝ) (δ : ℝ) (B m : ℕ) : Prop :=
  (∀ i, q.take i ≤ B * m ∧ (q.take i ≠ 0 → δ ≤ p i)) ∧
  ∀ j, (∀ i, q.put j i ≤ B * m) ∧
    total p (q.put j) + q.cost j + m * δ ≤ total p q.take

def affects (q : Intervention I E) (i : I) : Prop :=
  q.take i ≠ 0 ∨ ∃ j, q.put j i ≠ 0

end Intervention

namespace Stock

omit [Fintype I] in
theorem collect_nonzero [DecidableEq I] {g : J → I} {x : J → ℕ} {i : I}
    (h : collect g x i ≠ 0) : ∃ j, g j = i ∧ x j ≠ 0 := by
  obtain ⟨j, hj, hn⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨j, (mem_filter.mp hj).2, hn⟩

omit [Fintype I] in
theorem collect_inj [DecidableEq I] {g : J → I} (hg : Function.Injective g)
    (x : J → ℕ) (j : J) : collect g x (g j) = x j := by
  unfold collect
  exact sum_eq_single j (fun k hk hn => (hn (hg (mem_filter.mp hk).2)).elim) (by simp)

theorem total_split (p : I → ℝ) (x : I ⊕ E → ℕ) :
    total (Sum.elim p (fun _ => 1)) x = total p (x ∘ Sum.inl) + (∑ e, x (.inr e) : ℕ) := by
  simp [total, Fintype.sum_sum_type]

end Stock

namespace Proposal

variable {K S : Type} [Field K] [Fintype S] {T : J → Tensor K S} {H : ℝ}
  [DecidableEq I] [DecidableEq E] [DecidableEq J]
  (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m : ℕ)

def trade : Intervention I E where
  choice := ↥(histograms q.move.letter m)
  take := collect g (copies q.demand (q.move.block * m)) ∘ Sum.inl
  put j := collect g (q.output u m j.val) ∘ Sum.inl
  core j := collect g (q.output u m j.val) ∘ Sum.inr

omit [Fintype I] [Fintype E] in
theorem trade_support {i : I} (h : (q.trade g u m).affects i) : ∃ j, g j = .inl i := by
  rcases h with h | ⟨_, h⟩ <;>
    obtain ⟨j, hj, _⟩ := collect_nonzero h <;> exact ⟨j, hj⟩

omit [Fintype I] [Fintype E] in
theorem take_core (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i) (e : E) :
    collect g (copies q.demand (q.move.block * m)) (.inr e) = 0 := by
  by_contra h
  obtain ⟨j, hj, hn⟩ := collect_nonzero h
  obtain ⟨i, hi⟩ := hd j (by by_contra h; simp [copies, h] at hn)
  rw [hi] at hj
  contradiction

theorem trade_efficient (hg : Function.Injective g)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i)
    (hu : ∀ j ∈ u, ∃ e, g j = .inr e) (hc : (u.card : ℝ) ≤ H)
    {p : I → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : q.Works δ (Sum.elim p (fun _ => 1) ∘ g))
    {B : ℕ} (hb : q.move.block ≤ B) (ho : ∀ j, ∑ k, q.move.count j k ≤ B) :
    (q.trade g u m).Efficient p δ B m := by
  let P : I ⊕ E → ℝ := Sum.elim p (fun _ => 1)
  have hcore : ∑ i ∈ u, (P ∘ g) i ≤ H := by
    refine le_trans ?_ hc
    rw [show (u.card : ℝ) = ∑ _ ∈ u, (1 : ℝ) by simp]
    apply sum_le_sum
    intro j hj
    obtain ⟨e, he⟩ := hu j hj
    simp [P, he]
  constructor
  · intro i
    by_cases hz : (q.trade g u m).take i = 0
    · simp [hz]
    obtain ⟨j, hj, hne⟩ := collect_nonzero hz
    have hjd : j ∈ q.demand := by by_contra h; simp [copies, h] at hne
    refine ⟨?_, fun _ => ?_⟩
    · change collect g _ (.inl i) ≤ _
      rw [← hj, collect_inj hg, copies, ite_eq_left hjd]
      exact Nat.mul_le_mul_right m hb
    · simpa [hj] using (hw.1 j hjd).le
  intro h
  constructor
  · intro i
    by_cases hz : (q.trade g u m).put h i = 0
    · simp [hz]
    obtain ⟨j, hj, _⟩ := collect_nonzero hz
    have hju : j ∉ u := by
      intro hj'
      obtain ⟨e, he⟩ := hu j hj'
      rw [hj] at he
      contradiction
    change collect g _ (.inl i) ≤ _
    rw [← hj, collect_inj hg, output, copies, ite_eq_right hju, zero_add]
    calc
      _ ≤ ∑ k, B * h.val k := by
        apply sum_le_sum
        intro k _
        apply Nat.mul_le_mul_right
        exact (sum_le_sum_of_subset (filter_subset _ _)).trans (ho k)
      _ = _ := by rw [← mul_sum, mem_histograms.mp h.property]
  · have hs := q.batch_cost u (P ∘ g) hw hcore h.property
    have hy : total p (q.trade g u m).take = (q.move.block * m : ℕ) * ∑ j ∈ q.demand, (P ∘ g) j := by
      rw [← total_copies, ← total_collect, total_split]
      simp only [q.take_core g m hd, sum_const_zero, Nat.cast_zero, add_zero]
      rfl
    rw [← total_collect, total_split] at hs
    change total p ((q.trade g u m).put h) + (q.trade g u m).cost h ≤ _ at hs
    have hm : (m : ℝ) ≤ (q.move.block * m : ℕ) := by
      exact_mod_cast Nat.le_mul_of_pos_left m q.move.positive
    linarith only [hs, hy, mul_le_mul_of_nonneg_right hm hδ]

end Proposal
end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Simultaneous inventory changes

Bounded overlap suffices. A smaller batch per center allows all
selected centers to act simultaneously, without choosing a packing.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.Intervention

open Stock Spectral Finset

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J] [DecidableEq J]
variable (q : J → Intervention I E)

def parallel : Intervention I E where
  choice := ∀ j, (q j).choice
  take i := ∑ j, (q j).take i
  put u i := ∑ j, (q j).put (u j) i
  core u e := ∑ j, (q j).core (u j) e

def Overlap (N : ℕ) : Prop :=
  ∀ i, ∃ U : Finset J, U.card ≤ N ∧ ∀ j, (q j).affects i → j ∈ U

theorem parallel_bounds {N B m : ℕ} {p : I → ℝ} {δ : ℝ}
    (ho : Overlap q N) (h : ∀ j, (q j).Efficient p δ B m) (i : I) :
    (parallel q).take i ≤ N * (B * m) ∧ ((parallel q).take i ≠ 0 → δ ≤ p i) ∧
      ∀ u, (parallel q).put u i ≤ N * (B * m) := by
  obtain ⟨U, hu, hl⟩ := ho i
  have bound (f : J → ℕ) (hf : ∀ j, f j ≤ B * m) (hs : ∀ j, f j ≠ 0 → (q j).affects i) :
      ∑ j, f j ≤ N * (B * m) := by
    rw [← sum_subset (subset_univ U) (fun j _ hj => Classical.byContradiction
      (fun h => hj (hl j (hs j h))))]
    refine (sum_le_sum (fun j _ => hf j)).trans ?_
    simpa using Nat.mul_le_mul_right (B * m) hu
  refine ⟨bound _ (fun j => ((h j).1 i).1) (fun _ => Or.inl), ?_, ?_⟩
  · intro ht
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero ht
    exact ((h j).1 i).2 hj
  · intro u
    exact bound _ (fun j => ((h j).2 (u j)).1 i) (fun j h => .inr ⟨u j, h⟩)

end Unification.OmegaNetworks.Compression.Routing.Intervention
end
