-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceMarket

/-!
# Paying for outstanding requests

Stock is measured in raw bits, with the batch scale absorbed into the
smoothing parameter. The potential is the maximum linear valuation
minus a quadratic penalty under a separate price cap for each type.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

def value (μ a z : ℝ) : ℝ := z * price μ a z - μ * (price μ a z) ^ 2 / 2

section Scalar

variable {μ a y z : ℝ}

theorem price_nonneg (hμ : 0 < μ) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    0 ≤ price μ a z := le_min ha (div_nonneg hz hμ.le)

theorem mul_price_le (hμ : 0 < μ) : μ * price μ a z ≤ z := by
  rw [mul_comm]
  exact (le_div_iff₀ hμ).mp (min_le_right _ _)

/-- The first-order condition remains valid when the cap binds. -/
private theorem first_order (hμ : 0 < μ) {b : ℝ} (hb : b ≤ a) :
    (b - price μ a z) * (z - μ * price μ a z) ≤ 0 := by
  rcases le_total a (z / μ) with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by rw [price, min_eq_left h]; exact hb))
      (sub_nonneg.mpr (mul_price_le hμ))
  · rw [price, min_eq_right h, mul_div_cancel₀ _ hμ.ne', sub_self, mul_zero]

private theorem value_optimal (hμ : 0 < μ) {b : ℝ} (hb : b ≤ a) :
    z * b - μ * b ^ 2 / 2 ≤ value μ a z := by
  unfold value
  nlinarith only [first_order (z := z) hμ hb, mul_nonneg hμ.le (sq_nonneg (b - price μ a z))]

theorem value_zero (ha : 0 ≤ a) : value μ a 0 = 0 := by
  simp [value, price, ha]

theorem value_close (hμ : 0 < μ) : a * z ≤ value μ a z + μ * a ^ 2 / 2 := by
  linarith only [value_optimal (z := z) hμ (le_refl a)]

theorem value_increment (hμ : 0 < μ) :
    value μ a y ≤ value μ a z + price μ a z * (y - z) + (y - z) ^ 2 / (2 * μ) := by
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ (mul_pos zero_lt_two hμ)).mpr
  have h := first_order (z := z) hμ (price_le (μ := μ) (a := a) (z := y))
  unfold value
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hμ.le h,
    sq_nonneg (μ * (price μ a y - price μ a z) - (y - z))]

end Scalar

variable {I : Type*} [Fintype I]

def potential (μ : ℝ) (a : I → ℝ) (z : I → ℕ) : ℝ :=
  ∑ i, value μ (a i) (z i)

variable {μ : ℝ} {a : I → ℝ} {y z : I → ℕ}

theorem potential_zero (ha : ∀ i, 0 ≤ a i) : potential μ a 0 = 0 := by
  simp [potential, value_zero (ha _)]

theorem potential_close (hμ : 0 < μ) :
    ∑ i, a i * z i ≤ potential μ a z + μ * (∑ i, a i ^ 2) / 2 := by
  rw [potential, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => value_close hμ)

theorem potential_increment (hμ : 0 < μ) :
    potential μ a y ≤ potential μ a z + (∑ i, price μ (a i) (z i) * ((y i : ℝ) - z i)) +
      (∑ i, ((y i : ℝ) - z i) ^ 2) / (2 * μ) := by
  rw [potential, potential, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => value_increment hμ)

end Unification.OmegaNetworks.Compression.Routing
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.Intervention

open Stock Spectral Finset

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J] [DecidableEq J]
variable (q : J → Intervention I E)

theorem parallel_saving {B m : ℕ} {p : I → ℝ} {δ : ℝ}
    (h : ∀ j, (q j).Efficient p δ B m) (u : (parallel q).choice) :
    total p ((parallel q).put u) + (parallel q).cost u + Fintype.card J * ((m : ℝ) * δ) ≤
      total p (parallel q).take := by
  have hp (z : J → I → ℕ) : total p (fun i => ∑ j, z j i) = ∑ j, total p (z j) := by
    simpa using total_sum p z (fun _ => 1)
  have hc : (parallel q).cost u = ∑ j, (q j).cost (u j) := sum_comm
  rw [hc, Nat.cast_sum]
  change total p (fun i => ∑ j, (q j).put (u j) i) + _ + _ ≤ total p (fun i => ∑ j, (q j).take i)
  rw [hp, hp]
  simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => ((h j).2 (u j)).2)

/-- The account drops by the linear saving minus a quadratic error. -/
theorem parallel_change {N B m M : ℕ} (d : I → ℕ) (hd : ∀ i, d i ≤ M) {a : I → ℝ} {z : I → ℕ} {μ δ : ℝ} (hμ : 0 < μ)
    (ho : Overlap q N) (h : ∀ j, (q j).Efficient (fun i => price μ (a i) (z i)) δ B m)
    (hs : (N * (B * m) : ℕ) ≤ μ * δ) :
    (parallel q).take ≤ z ∧ ∀ u,
      potential μ a ((parallel q).next z u + d) + (parallel q).cost u +
        Fintype.card J * ((m : ℝ) * δ) ≤
        potential μ a z + total (fun i => price μ (a i) (z i)) d +
          Fintype.card I * (((N * (B * m) : ℕ) : ℝ) + M) ^ 2 / (2 * μ) := by
  let Q := parallel q
  let t : ℝ := (N * (B * m) : ℕ)
  have ht (i) : (Q.take i : ℝ) ≤ t := Nat.cast_le.mpr (parallel_bounds q ho h i).1
  have hz : Q.take ≤ z := by
    intro i
    by_cases he : Q.take i = 0
    · simp [he]
    apply (Nat.cast_le (α := ℝ)).mp
    refine (ht i).trans (hs.trans ?_)
    exact (mul_le_mul_of_nonneg_left ((parallel_bounds q ho h i).2.1 he) hμ.le).trans
      (mul_price_le hμ)
  refine ⟨hz, fun u => ?_⟩
  let p i := price μ (a i) (z i)
  let y := Q.next z u + d
  have diff (i) : (y i : ℝ) - z i = (Q.put u i : ℝ) - Q.take i + d i := by
    simp only [y, Pi.add_apply, next, Nat.cast_add, Nat.cast_sub (hz i)]
    ring
  have linear : (∑ i, p i * ((y i : ℝ) - z i)) = total p (Q.put u) - total p Q.take + total p d := by
    simp only [diff, total, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have error : (∑ i, ((y i : ℝ) - z i) ^ 2) ≤ Fintype.card I * (t + M) ^ 2 := by
    rw [show (Fintype.card I : ℝ) * (t + M) ^ 2 = ∑ _ : I, (t + M) ^ 2 by simp]
    apply sum_le_sum
    intro i _
    rw [diff]
    have hk : (Q.put u i : ℝ) ≤ t := Nat.cast_le.mpr ((parallel_bounds q ho h i).2.2 u)
    have hi : (d i : ℝ) ≤ M := Nat.cast_le.mpr (hd i)
    nlinarith only [hk, ht i, hi, Nat.cast_nonneg (α := ℝ) (Q.take i), Nat.cast_nonneg (α := ℝ) (Q.put u i),
      Nat.cast_nonneg (α := ℝ) (d i)]
  have inc := potential_increment (z := z) (y := y) (a := a) hμ
  rw [linear] at inc
  have red := parallel_saving q h u
  change total p (Q.put u) + Q.cost u + _ ≤ total p Q.take at red
  change potential μ a y + Q.cost u + _ ≤ potential μ a z + total p d + Fintype.card I * (t + M) ^ 2 / (2 * μ)
  linarith only [inc, red, div_le_div_of_nonneg_right error (by positivity : 0 ≤ 2 * μ)]

end Unification.OmegaNetworks.Compression.Routing.Intervention
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open Stock Finset

section Run

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (L : Finset I) (a : I → ℝ) (Q : (I → ℕ) → Intervention I E) (budget : ℝ)

private theorem runs_of_change {μ : ℝ} (hμ : 0 < μ) (r : ℝ)
    (h : ∀ z, (Q z).take ≤ z ∧ ∀ j,
      potential μ a ((Q z).next z j + copies L 1) + (Q z).cost j ≤ potential μ a z + r)
    (k : ℕ) (z : I → ℕ) (v : ℝ)
    (hv : v + potential μ a z + r * k + μ * (∑ i, a i ^ 2) / 2 ≤ budget) : Runs L a Q budget k z v := by
  induction k generalizing z v with
  | zero =>
    have he : total a z ≤ potential μ a z + μ * (∑ i, a i ^ 2) / 2 := by
      simpa only [total, mul_comm] using potential_close (z := z) (a := a) hμ
    change v + total a z ≤ budget
    simp only [Nat.cast_zero, mul_zero, add_zero] at hv
    linarith
  | succ k ih =>
    obtain ⟨hq, hg⟩ := h z
    refine ⟨hq, fun j => ih _ _ ?_⟩
    rw [Nat.cast_succ] at hv
    linarith only [hv, hg j]

end Run

theorem schedule (N B A m₀ : ℕ) {δ ρ C : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ h μ W : ℕ, m₀ ≤ 2 ^ h ∧ 0 < μ ∧ 4 ≤ W ∧
      ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (L : Finset I)
        (a : I → ℝ) (Q : (I → ℕ) → Intervention I E),
        Fintype.card I ≤ A * L.card → (∀ i, 0 ≤ a i ∧ a i ≤ A) →
        (∀ z : I → ℕ, let p := fun i => price μ (a i) (z i)
          ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (q : J → Intervention I E),
            (C * L.card < ∑ i ∈ L, p i → ρ * L.card ≤ Fintype.card J) ∧
            Intervention.Overlap q N ∧ (∀ j, (q j).Efficient p δ B (2 ^ h)) ∧
            Q z = Intervention.parallel q) →
        Runs L a Q ((C + 2) * L.card * W) W 0 0 := by
  obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (max (m₀ : ℝ) (A / (ρ * δ))) (by norm_num : (1 : ℝ) < 2)
  let m : ℕ := 2 ^ h
  have hm : m₀ ≤ 2 ^ h := by exact_mod_cast ((le_max_left _ _).trans_lt hh).le
  have hpay : (A : ℝ) ≤ (m : ℝ) * (ρ * δ) := by
    simpa [m] using ((div_lt_iff₀ (mul_pos hρ hδ)).mp ((le_max_right _ _).trans_lt hh)).le
  let R := N * (B * m)
  obtain ⟨μ, hμ⟩ := exists_nat_gt (max ((R : ℝ) / δ) ((A : ℝ) * ((R : ℝ) + 1) ^ 2))
  have hsize := ((div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hμ)).le
  have herr := ((le_max_right _ _).trans_lt hμ).le
  have hμpos : (0 : ℝ) < μ := (show (0 : ℝ) ≤ _ by positivity).trans_lt hμ
  let W := μ * (A ^ 3 + 4)
  have hW : 4 ≤ W := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.cast_pos.mp hμpos))
  refine ⟨h, μ, W, hm, Nat.cast_pos.mp hμpos, hW, ?_⟩
  intro I E _ _ _ L a Q hi ha hact
  have hi' : (Fintype.card I : ℝ) ≤ A * (L.card : ℝ) := by exact_mod_cast hi
  have hl : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
  have error : (Fintype.card I : ℝ) * ((R : ℝ) + 1) ^ 2 / (2 * μ) ≤ L.card := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left herr hl, mul_nonneg hl hμpos.le,
      mul_le_mul_of_nonneg_right hi' (sq_nonneg ((R : ℝ) + 1))]
  apply runs_of_change L a Q _ hμpos ((C + 1) * L.card)
  · intro z
    let p i := price (μ : ℝ) (a i) (z i)
    obtain ⟨J, _, _, q, hd, ho, he, hq⟩ := hact z
    rw [hq]
    obtain ⟨hz, ht⟩ := Intervention.parallel_change q (copies L 1) (M := 1)
      (by intro i; unfold copies; split <;> omega) hμpos ho he hsize
    have cost : ∑ i ∈ L, p i ≤ C * L.card + Fintype.card J * ((m : ℝ) * δ) := by
      by_cases hp : C * L.card < ∑ i ∈ L, p i
      · have hmax : ∑ i ∈ L, p i ≤ L.card * (A : ℝ) := by
          simpa using sum_le_sum (s := L) (fun i _ => (show p i ≤ (A : ℝ) from price_le.trans (ha i).2))
        linarith only [hmax, mul_nonneg hC hl, mul_le_mul_of_nonneg_left hpay hl,
          mul_le_mul_of_nonneg_right (hd hp) (by positivity : 0 ≤ (m : ℝ) * δ)]
      · exact (le_of_not_gt hp).trans (le_add_of_nonneg_right (by positivity))
    refine ⟨hz, fun j => ?_⟩
    have hg := ht j
    rw [total_copies, Nat.cast_one, one_mul] at hg
    change _ + _ + Fintype.card J * ((m : ℝ) * δ) ≤ _ + ∑ i ∈ L, p i +
      (Fintype.card I : ℝ) * ((R : ℝ) + 1) ^ 2 / (2 * μ) at hg
    linarith only [hg, error, cost]
  · have hsum : ∑ i, a i ^ 2 ≤ L.card * (A : ℝ) ^ 3 := calc
      _ ≤ ∑ _ : I, (A : ℝ) ^ 2 := sum_le_sum fun i _ => pow_le_pow_left₀ (ha i).1 (ha i).2 _
      _ ≤ _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        nlinarith only [mul_le_mul_of_nonneg_right hi' (sq_nonneg (A : ℝ))]
    rw [potential_zero (fun i => (ha i).1)]
    unfold W
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hsum hμpos.le, mul_nonneg hl hμpos.le,
      show 0 ≤ (L.card : ℝ) * (μ : ℝ) * (A : ℝ) ^ 3 by positivity]

end Unification.OmegaNetworks.Compression.Routing
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Spectral
open scoped Classical

namespace Market

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] {N : ℕ}

variable (b : Market I N) (A : Finset (Tensor K S))

theorem card_request :
    Fintype.card (b.Request A) ≤ Fintype.card I * (1 + N ^ Fintype.card S * A.card) := by
  have ht : Fintype.card (Set.range (b.tuple (S := S))) ≤ Fintype.card I * N ^ Fintype.card S := by
    refine (Fintype.card_le_of_surjective (Set.rangeFactorization b.tuple) ?_).trans ?_
    · rintro ⟨_, j, rfl⟩
      exact ⟨j, rfl⟩
    · simp only [Fintype.card_sigma, Fintype.card_fun, Site, Fintype.card_fin]
      calc
        _ ≤ ∑ _ : I, N ^ Fintype.card S := Finset.sum_le_sum fun i _ =>
          Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (b.size i).isLt) _
        _ = _ := by simp
  simp only [Request, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    mul_add, mul_one, ← mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _

end Market
end Unification.OmegaNetworks.Compression.Routing
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.Market

open Spectral
open scoped Classical BigOperators

variable {I S K : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Field K]
  {N : ℕ} (b : Market I N) (A : Finset (Tensor K S))

omit [DecidableEq I] [DecidableEq S] in
theorem card_payload : (b.payload A).card = Fintype.card I := by simp [payload]

end Unification.OmegaNetworks.Compression.Routing.Market
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.Atlas

open Spectral Finset

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]
  {N : ℕ} {A : Finset (Tensor K S)} {ρ : ℝ}

/-- The atlas has finitely many shapes and finitely many moves at each shape. -/
theorem bound {M : ℝ} (a : Atlas N A M ρ) (f : (b : Shape N) → b.Move A → ℕ) :
    ∃ D, ∀ b q, q ∈ a.menu b → f b q ≤ D := by
  classical
  let _ : Fintype (Shape N) := Fintype.ofFinite _
  let g (b : Shape N) := (a.menu b).sup (f b)
  exact ⟨univ.sup g, fun b q h =>
    (le_sup (f := f b) h).trans (le_sup (f := g) (mem_univ b))⟩

end Unification.OmegaNetworks.Compression.Routing.Atlas
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Spectral
open scoped Classical

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  {A : Finset (Tensor K S)} {N M : ℕ} {ρ : ℝ} (a : Atlas N A M ρ)

namespace Atlas

theorem room : ∃ m₀ : ℕ, ∀ m ≥ m₀, a.Room m := by
  obtain ⟨C, hC⟩ := a.bound (fun _ q => Fintype.card q.move.letter)
  obtain ⟨D, hD⟩ := a.bound (fun _ q => Fintype.card q.move.letter * q.move.block * q.demand.card * M)
  obtain ⟨t, ht⟩ := exists_nat_gt ((D : ℝ) / (a.margin / 2))
  refine ⟨max C t, fun m hm s q hq => ⟨(hC _ _ hq).trans ((le_max_left _ _).trans hm), ?_⟩⟩
  intro p hp
  calc
    _ ≤ (Fintype.card q.move.letter : ℝ) * q.move.block * (q.demand.card * M) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa using Finset.sum_le_sum (s := q.demand) fun i _ => hp i
    _ ≤ (D : ℝ) := by rw [← mul_assoc]; exact_mod_cast hD _ _ hq
    _ ≤ _ := (div_le_iff₀ (half_pos a.positive)).mp (ht.le.trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans hm)))

end Atlas

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# A local schedule independent of the payload width
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Spectral
open scoped Classical BigOperators

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  {A : Finset (Tensor K S)} {N M : ℕ} {ρ : ℝ} (b : Market I N) (a : Atlas N A M ρ)

namespace Market

omit [DecidableEq I] in
theorem active_count [Nonempty I] (hM : 1 ≤ M) (d : ℕ) (hf : b.Frequent A ρ d)
    (p : b.Request A → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 (M : ℝ)) (hd : ∀ i, |p (.inl i)| ≤ d)
    (h : 1201 * (b.payload A).card < ∑ i ∈ b.payload A, p i) :
    ρ * (b.payload A).card ≤ Fintype.card (b.active a p) := by
  have h' : 1201 < (𝔼 i, p (.inl i)) := by
    rw [Fintype.expect_eq_sum_div_card, lt_div_iff₀ (by positivity)]
    rw [card_payload, payload, Finset.sum_map] at h
    exact h
  obtain ⟨J, hJ, hj⟩ := hf p hd h'
  have sub : J ⊆ b.active a p := by
    intro i hi
    let g := b.assign A i
    have hb (j) : b.rates A p (g j) ∈ Set.Icc 0 (M : ℝ) := by
      cases g j with
      | inl x => exact hp x
      | inr x => exact ⟨zero_le_one, Nat.one_le_cast.mpr hM⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (a.detect (b.code i) (b.rates A p ∘ g)
      ⟨fun j => (hb j).1, fun j => (hb j).2⟩).resolve_left (hj _ hi)⟩
  rw [card_payload, Fintype.card_coe]
  exact hJ.le.trans (Nat.cast_le.mpr (Finset.card_le_card sub))

end Market

theorem Atlas.schedule [Nonempty S] (hM : 1 ≤ M) (hρ : 0 < ρ) :
    ∃ h μ W : ℕ, a.Room (2 ^ h) ∧ 0 < μ ∧ 4 ≤ W ∧
      ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (b : Market I N) (d : ℕ), d ≤ M →
        b.Frequent A ρ d →
          Runs (b.payload A) (b.cap A d M) (b.decision a μ d (2 ^ h)) (1203 * Fintype.card I * W) W 0 0 := by
  let C := max M (1 + N ^ Fintype.card S * A.card)
  obtain ⟨m₀, hm₀⟩ := a.room
  obtain ⟨h, μ, W, hm, hμ, hw, hr⟩ := Routing.schedule N (2 * a.capacity) C m₀
    (half_pos a.positive) hρ (show (0 : ℝ) ≤ 1201 by norm_num)
  have room := hm₀ _ hm
  refine ⟨h, μ, W, room, hμ, hw, fun I _ _ _ b d hd hf => ?_⟩
  have hb (i) : 0 ≤ b.cap A d M i ∧ b.cap A d M i ≤ M := by
    cases i with
    | inl x => exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hd⟩
    | inr x => exact ⟨Nat.cast_nonneg _, le_rfl⟩
  rw [show (1203 : ℝ) = 1201 + 2 by norm_num, ← b.card_payload A]
  apply hr
  · rw [b.card_payload, mul_comm]
    exact (b.card_request A).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  · exact fun i => ⟨(hb i).1, (hb i).2.trans (Nat.cast_le.mpr (le_max_left _ _))⟩
  · intro z
    let p i := price μ (b.cap A d M i) (z i)
    have hp (i) : p i ∈ Set.Icc 0 (M : ℝ) :=
      ⟨price_nonneg (Nat.cast_pos.mpr hμ) (hb i).1 (Nat.cast_nonneg _), price_le.trans (hb i).2⟩
    have hv (i) : |p (.inl i)| ≤ d := by
      rw [abs_of_nonneg (hp _).1]
      exact price_le
    exact ⟨b.active a p, inferInstance, inferInstance, b.localMove a p (2 ^ h),
      b.active_count a hM d hf p hp hv, b.local_overlap a p (2 ^ h),
      b.local_efficient a p (2 ^ h) room hM (fun i => (hp i).2), rfl⟩

end Unification.OmegaNetworks.Compression.Routing
end
