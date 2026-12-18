-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceGeodesics
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Basic.Real.Basic

/-!
# Reconstruction of one rational variable

The compatibility conditions produced by eliminating one variable from a finite
system of affine inequalities suffice to reconstruct that variable over `ℚ`.
-/

namespace Unification.OmegaNetworks.States

/-- The one-variable reconstruction step of variable elimination.
Zero coefficients require a nonnegative constant, and each positive/negative
pair requires a nonnegative elimination combination. These conditions suffice
for a rational solution to every original inequality. -/
theorem exists_nonneg_affine_of_pairwise {ι : Type*} [Fintype ι]
    (a b : ι → ℚ)
    (hzero : ∀ i, a i = 0 → 0 ≤ b i)
    (hpair : ∀ i j, 0 < a i → a j < 0 →
      0 ≤ (-a j) * b i + a i * b j) :
    ∃ x : ℚ, ∀ i, 0 ≤ a i * x + b i := by
  classical
  let P : Finset ι := Finset.univ.filter (fun i => 0 < a i)
  by_cases hP : P.Nonempty
  · obtain ⟨p, hpP, hmax⟩ := P.exists_max_image (fun i => -b i / a i) hP
    have hp : 0 < a p := (Finset.mem_filter.mp hpP).2
    have hpx : a p * (-b p / a p) = -b p :=
      mul_div_cancel₀ _ (ne_of_gt hp)
    refine ⟨-b p / a p, ?_⟩
    intro i
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · have hprod : 0 ≤ a p * (a i * (-b p / a p) + b i) := by
        calc
          0 ≤ (-a i) * b p + a p * b i := hpair p i hp hi
          _ = a i * (a p * (-b p / a p)) + a p * b i := by
            rw [hpx]
            ring
          _ = a p * (a i * (-b p / a p) + b i) := by ring
      exact nonneg_of_mul_nonneg_right hprod hp
    · simpa [hi] using hzero i hi
    · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hbound : -b i ≤ a i * (-b p / a p) :=
        (div_le_iff₀' hi).mp (hmax i hiP)
      linarith only [hbound]
  · have hnonpos : ∀ i, a i ≤ 0 := by
      intro i
      apply le_of_not_gt
      intro hi
      exact hP ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let N : Finset ι := Finset.univ.filter (fun i => a i < 0)
    by_cases hN : N.Nonempty
    · obtain ⟨n, hnN, hmin⟩ := N.exists_min_image (fun i => -b i / a i) hN
      refine ⟨-b n / a n, ?_⟩
      intro i
      by_cases hi : a i < 0
      · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hbound : -b i ≤ a i * (-b n / a n) :=
          (le_div_iff_of_neg' hi).mp (hmin i hiN)
        linarith only [hbound]
      · have hi0 : a i = 0 := le_antisymm (hnonpos i) (le_of_not_gt hi)
        simpa [hi0] using hzero i hi0
    · refine ⟨0, ?_⟩
      intro i
      have hnonneg : 0 ≤ a i := by
        apply le_of_not_gt
        intro hi
        exact hN ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hi0 : a i = 0 := le_antisymm (hnonpos i) hnonneg
      simpa using hzero i hi0

end Unification.OmegaNetworks.States

/-!
# Finite rational alternatives

Variable elimination proves the rational alternative directly.
The proof keeps the nonnegative combination of original rows at every
elimination step.  Consequently the obstruction has rational coefficients;
neither a real separation theorem nor a rational-density premise is assumed.
-/

open scoped BigOperators

namespace Unification.OmegaNetworks.States.AdditiveCone

universe u

/-- A negative constant obtained as a nonnegative rational combination of rows. -/
structure RationalCertificate {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin n → ℚ) (b : ι → ℚ) where
  weight : ι → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  cancel : ∀ k, ∑ i, weight i * a i k = 0
  negative : ∑ i, weight i * b i < 0

theorem weighted_sum_assoc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d : κ → ℚ) (w : κ → ι → ℚ) (v : ι → ℚ) :
    (∑ i, (∑ j, d j * w j i) * v i) =
      ∑ j, d j * (∑ i, w j i * v i) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private abbrev EliminationIndex {ι : Type u} {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) :=
  {i : ι // a i 0 = 0} ⊕
    ({i : ι // 0 < a i 0} × {i : ι // a i 0 < 0})

private noncomputable def eliminationWeight {ι : Type u} {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) (j : EliminationIndex a) (i : ι) : ℚ := by
  classical
  exact match j with
  | Sum.inl z => if i = z.val then 1 else 0
  | Sum.inr p =>
      (if i = p.1.val then -a p.2.val 0 else 0) +
      (if i = p.2.val then a p.1.val 0 else 0)

private theorem eliminationWeight_nonneg {ι : Type u} {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) (j : EliminationIndex a) (i : ι) :
    0 ≤ eliminationWeight a j i := by
  classical
  cases j with
  | inl z => simp only [eliminationWeight]; split <;> norm_num
  | inr p =>
      simp only [eliminationWeight]
      apply add_nonneg
      · split
        · exact neg_nonneg.mpr p.2.property.le
        · exact le_rfl
      · split
        · exact p.1.property.le
        · exact le_rfl

private theorem eliminationWeight_zero {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) (z : {i : ι // a i 0 = 0})
    (v : ι → ℚ) :
    (∑ i, eliminationWeight a (Sum.inl z) i * v i) = v z.val := by
  classical
  simp [eliminationWeight]

private theorem eliminationWeight_pair {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ)
    (p : {i : ι // 0 < a i 0} × {i : ι // a i 0 < 0}) (v : ι → ℚ) :
    (∑ i, eliminationWeight a (Sum.inr p) i * v i) =
      (-a p.2.val 0) * v p.1.val + a p.1.val 0 * v p.2.val := by
  classical
  simp [eliminationWeight, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem eliminationWeight_head {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) (j : EliminationIndex a) :
    (∑ i, eliminationWeight a j i * a i 0) = 0 := by
  cases j with
  | inl z => rw [eliminationWeight_zero]; exact z.property
  | inr p => rw [eliminationWeight_pair]; ring

/-- A finite rational affine system has a solution or a rational obstruction.
    The alternatives are constructed by elimination of one coordinate at a time. -/
theorem rational_alternative (n : ℕ) :
    ∀ {ι : Type u} [Fintype ι] (a : ι → Fin n → ℚ) (b : ι → ℚ),
      (∃ x : Fin n → ℚ, ∀ i, 0 ≤ (∑ k, a i k * x k) + b i) ∨
        Nonempty (RationalCertificate a b) := by
  classical
  induction n with
  | zero =>
      intro ι _ a b
      by_cases h : ∀ i, 0 ≤ b i
      · left
        exact ⟨Fin.elim0, by simpa using h⟩
      · right
        obtain ⟨i, hi⟩ := not_forall.mp h
        have hi : b i < 0 := lt_of_not_ge hi
        refine ⟨{
          weight := fun j => if j = i then 1 else 0
          nonneg := ?_
          cancel := ?_
          negative := ?_
        }⟩
        · intro j; split <;> norm_num
        · intro k; exact Fin.elim0 k
        · simpa using hi
  | succ n ih =>
      intro ι _ a b
      let J := EliminationIndex a
      let : Fintype J := inferInstanceAs (Fintype (EliminationIndex a))
      let w : J → ι → ℚ := eliminationWeight a
      let a' : J → Fin n → ℚ := fun j k => ∑ i, w j i * a i k.succ
      let b' : J → ℚ := fun j => ∑ i, w j i * b i
      rcases ih a' b' with h | hc
      · obtain ⟨x, hx⟩ := h
        let residual : ι → ℚ := fun i => (∑ k, a i k.succ * x k) + b i
        have hres (j : J) : 0 ≤ ∑ i, w j i * residual i := by
          have heq : (∑ i, w j i * residual i) =
              (∑ k, a' j k * x k) + b' j := by
            simp only [residual, mul_add, Finset.sum_add_distrib, b', a']
            congr 1
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro k hk
            apply Finset.sum_congr rfl
            intro i hi
            ring
          rw [heq]
          exact hx j
        have hz : ∀ i, a i 0 = 0 → 0 ≤ residual i := by
          intro i hi
          have h := hres (Sum.inl ⟨i, hi⟩)
          simpa only [w, eliminationWeight_zero] using h
        have hp : ∀ i j, 0 < a i 0 → a j 0 < 0 →
            0 ≤ (-a j 0) * residual i + a i 0 * residual j := by
          intro i j hi hj
          have h := hres (Sum.inr (⟨i, hi⟩, ⟨j, hj⟩))
          simpa only [w, eliminationWeight_pair] using h
        obtain ⟨x₀, hx₀⟩ := States.exists_nonneg_affine_of_pairwise
          (fun i => a i 0) residual hz hp
        left
        refine ⟨Fin.cases x₀ x, ?_⟩
        intro i
        simpa only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          residual, add_assoc] using hx₀ i
      · let c := Classical.choice hc
        right
        refine ⟨{
          weight := fun i => ∑ j, c.weight j * w j i
          nonneg := ?_
          cancel := ?_
          negative := ?_
        }⟩
        · intro i
          exact Finset.sum_nonneg fun j hj =>
            mul_nonneg (c.nonneg j) (eliminationWeight_nonneg a j i)
        · intro k
          refine Fin.cases ?_ (fun k => ?_) k
          · rw [weighted_sum_assoc]
            have hhead (j : J) : (∑ i, w j i * a i 0) = 0 :=
              eliminationWeight_head a j
            simp_rw [hhead, mul_zero]
            simp
          · rw [weighted_sum_assoc]
            exact c.cancel k
        · rw [weighted_sum_assoc]
          exact c.negative

/-- Infeasibility gives a certificate with rational coefficients. -/
theorem rational_certificate_of_infeasible {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin n → ℚ) (b : ι → ℚ)
    (h : ¬ ∃ x : Fin n → ℚ, ∀ i, 0 ≤ (∑ k, a i k * x k) + b i) :
    Nonempty (RationalCertificate a b) := by
  rcases rational_alternative n a b with hs | hc
  · exact False.elim (h hs)
  · exact hc

end Unification.OmegaNetworks.States.AdditiveCone

/-!
# Clearing denominators in finite rational cones

A single positive natural number clears every denominator of a finite rational
coefficient vector. The resulting integer vector preserves nonnegativity. The
last two lemmas transport finite linear identities through this construction.
-/

namespace Unification.OmegaNetworks.States.AdditiveCone

open scoped BigOperators

/-- A common positive denominator for a finite rational vector, with signs
preserved coordinatewise. The product construction includes the empty type. -/
theorem exists_pos_nat_mul_eq_int {ι : Type*} [Fintype ι] (c : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ,
      (∀ i, (z i : ℚ) = (m : ℚ) * c i) ∧
      (∀ i, 0 ≤ c i → 0 ≤ z i) := by
  classical
  let m : ℕ := ∏ i, (c i).den
  let z : ι → ℤ := fun i =>
    (∏ j ∈ Finset.univ.erase i, (c j).den : ℕ) * (c i).num
  have hm : 0 < m := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (c i).den_pos.ne')
  refine ⟨m, hm, z, ?_, ?_⟩
  · intro i
    have hprod : m = (∏ j ∈ Finset.univ.erase i, (c j).den) * (c i).den :=
      (Finset.prod_erase_mul Finset.univ (fun j => (c j).den)
        (Finset.mem_univ i)).symm
    dsimp only [z]
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [hprod, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num]
  · intro i hi
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Rat.num_nonneg.mpr hi)

/-- A nonnegative rational coefficient vector has a positive integral scaling
which is a nonnegative integer coefficient vector. -/
theorem exists_nonneg_int_scaling {ι : Type*} [Fintype ι]
    (c : ι → ℚ) (hc : ∀ i, 0 ≤ c i) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ,
      (∀ i, 0 ≤ z i) ∧ (∀ i, (z i : ℚ) = (m : ℚ) * c i) := by
  obtain ⟨m, hm, z, hz, hnonneg⟩ := exists_pos_nat_mul_eq_int c
  exact ⟨m, hm, z, fun i => hnonneg i (hc i), hz⟩

/-- Scaling rational coefficients scales each finite integer linear form. -/
theorem cast_sum_mul_of_cleared {ι : Type*} [Fintype ι]
    {c : ι → ℚ} {z : ι → ℤ} {m : ℕ}
    (hz : ∀ i, (z i : ℚ) = (m : ℚ) * c i) (v : ι → ℤ) :
    ((∑ i, z i * v i : ℤ) : ℚ) = (m : ℚ) * ∑ i, c i * (v i : ℚ) := by
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul, hz i, mul_assoc]

/-- A rational linear identity becomes an integer linear identity once its
coefficients have been cleared. -/
theorem sum_mul_eq_nat_mul_of_cleared {ι : Type*} [Fintype ι]
    {c : ι → ℚ} {z : ι → ℤ} {m : ℕ}
    (hz : ∀ i, (z i : ℚ) = (m : ℚ) * c i) (v : ι → ℤ) (b : ℤ)
    (h : ∑ i, c i * (v i : ℚ) = (b : ℚ)) :
    ∑ i, z i * v i = (m : ℤ) * b := by
  apply Rat.intCast_injective
  rw [cast_sum_mul_of_cleared hz v, h, Int.cast_mul, Int.cast_natCast]

end Unification.OmegaNetworks.States.AdditiveCone

/-!
# Integer finite obstruction

Integer-coefficient affine inequalities inherit a nonnegative integer
infeasibility certificate from rational variable elimination.  Paired
rows encode additive relations and normalization without quotienting a real
vector space or assuming a closed-cone theorem.
-/

open scoped BigOperators

namespace Unification.OmegaNetworks.States.AdditiveCone

universe u

/-- Infeasibility certificate with integer weights for a real-infeasible integer system. -/
theorem integer_certificate_of_no_real_solution {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin n → ℤ) (b : ι → ℤ)
    (h : ¬ ∃ x : Fin n → ℝ,
      ∀ i, 0 ≤ (∑ k, (a i k : ℝ) * x k) + (b i : ℝ)) :
    ∃ c : ι → ℤ, (∀ i, 0 ≤ c i) ∧
      (∀ k, ∑ i, c i * a i k = 0) ∧ (∑ i, c i * b i) < 0 := by
  classical
  have hq : ¬ ∃ x : Fin n → ℚ,
      ∀ i, 0 ≤ (∑ k, (a i k : ℚ) * x k) + (b i : ℚ) := by
    rintro ⟨x, hx⟩
    apply h
    refine ⟨fun k => (x k : ℝ), ?_⟩
    intro i
    change (0 : ℝ) ≤ (∑ k, (a i k : ℝ) * (x k : ℝ)) + (b i : ℝ)
    exact_mod_cast hx i
  obtain ⟨c⟩ := rational_certificate_of_infeasible
    (fun i k => (a i k : ℚ)) (fun i => (b i : ℚ)) hq
  obtain ⟨m, hm, z, hz, hzpos⟩ := exists_pos_nat_mul_eq_int c.weight
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  refine ⟨z, (fun i => hzpos i (c.nonneg i)), ?_, ?_⟩
  · intro k
    have heq : (∑ i, (z i : ℚ) * (a i k : ℚ)) = 0 := by
      simp_rw [hz]
      rw [show (∑ i, (m : ℚ) * c.weight i * (a i k : ℚ)) =
        (m : ℚ) * (∑ i, c.weight i * (a i k : ℚ)) by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring]
      rw [c.cancel, mul_zero]
    exact_mod_cast heq
  · have hneg : (∑ i, (z i : ℚ) * (b i : ℚ)) < 0 := by
      simp_rw [hz]
      rw [show (∑ i, (m : ℚ) * c.weight i * (b i : ℚ)) =
        (m : ℚ) * (∑ i, c.weight i * (b i : ℚ)) by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring]
      exact mul_neg_of_pos_of_neg hm' c.negative
    exact_mod_cast hneg

private abbrev NormalizedRow (ι κ : Type u) := ι ⊕ (κ ⊕ (κ ⊕ Bool))

private def normalizedCoefficients {ι κ : Type u} {n : ℕ}
    (g : ι → Fin n → ℤ) (r : κ → Fin n → ℤ) (unit : Fin n → ℤ) :
    NormalizedRow ι κ → Fin n → ℤ
  | Sum.inl i => g i
  | Sum.inr (Sum.inl j) => r j
  | Sum.inr (Sum.inr (Sum.inl j)) => fun k => -r j k
  | Sum.inr (Sum.inr (Sum.inr true)) => unit
  | Sum.inr (Sum.inr (Sum.inr false)) => fun k => -unit k

private def normalizedConstants {ι κ : Type u} : NormalizedRow ι κ → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr true)) => -1
  | Sum.inr (Sum.inr (Sum.inr false)) => 1

/-- A finite integer cone certificate.

Failure of a normalized real functional that kills the additive relations and
is nonnegative on the inequality vectors yields a strictly positive integer
multiple of the negative unit, with nonnegative integer cone coefficients and
unrestricted integer relation coefficients.
-/
theorem integer_cone_certificate_of_no_state
    {ι κ : Type u} [Fintype ι] [Fintype κ] {n : ℕ}
    (g : ι → Fin n → ℤ) (r : κ → Fin n → ℤ) (unit : Fin n → ℤ)
    (h : ¬ ∃ L : Fin n → ℝ,
      (∑ k, (unit k : ℝ) * L k) = 1 ∧
      (∀ i, 0 ≤ ∑ k, (g i k : ℝ) * L k) ∧
      (∀ j, (∑ k, (r j k : ℝ) * L k) = 0)) :
    ∃ m : ℤ, 0 < m ∧ ∃ c : ι → ℤ, ∃ d : κ → ℤ,
      (∀ i, 0 ≤ c i) ∧
      ∀ k, -m * unit k = (∑ i, c i * g i k) + ∑ j, d j * r j k := by
  classical
  let a := normalizedCoefficients g r unit
  let b : NormalizedRow ι κ → ℤ := normalizedConstants
  have hsys : ¬ ∃ L : Fin n → ℝ,
      ∀ i, 0 ≤ (∑ k, (a i k : ℝ) * L k) + (b i : ℝ) := by
    rintro ⟨L, hL⟩
    apply h
    refine ⟨L, ?_, ?_, ?_⟩
    · have hp := hL (Sum.inr (Sum.inr (Sum.inr true)))
      have hn := hL (Sum.inr (Sum.inr (Sum.inr false)))
      simp only [a, b, normalizedCoefficients, normalizedConstants,
        Int.cast_neg, Int.cast_one, neg_mul, Finset.sum_neg_distrib] at hp hn
      linarith
    · intro i
      have hi := hL (Sum.inl i)
      simpa only [a, b, normalizedCoefficients, normalizedConstants,
        Int.cast_zero, add_zero] using hi
    · intro j
      have hp := hL (Sum.inr (Sum.inl j))
      have hn := hL (Sum.inr (Sum.inr (Sum.inl j)))
      simp only [a, b, normalizedCoefficients, normalizedConstants,
        Int.cast_neg, Int.cast_zero, neg_mul, Finset.sum_neg_distrib, add_zero] at hp hn
      linarith
  obtain ⟨w, hwpos, hwzero, hwneg⟩ :=
    integer_certificate_of_no_real_solution a b hsys
  let α := w (Sum.inr (Sum.inr (Sum.inr true)))
  let β := w (Sum.inr (Sum.inr (Sum.inr false)))
  let c : ι → ℤ := fun i => w (Sum.inl i)
  let d : κ → ℤ := fun j =>
    w (Sum.inr (Sum.inl j)) - w (Sum.inr (Sum.inr (Sum.inl j)))
  have hm : 0 < α - β := by
    have hneg : -α + β < 0 := by
      simpa [b, normalizedConstants, Fintype.sum_sum_type, α, β] using hwneg
    linarith
  refine ⟨α - β, hm, c, d, (fun i => hwpos (Sum.inl i)), ?_⟩
  intro k
  have heq := hwzero k
  have heq' : (∑ i, c i * g i k) + (∑ j, d j * r j k) +
      (α - β) * unit k = 0 := by
    simp only [a, normalizedCoefficients, Fintype.sum_sum_type,
      Fintype.sum_bool, mul_neg, Finset.sum_neg_distrib] at heq
    simp only [d, sub_mul, Finset.sum_sub_distrib]
    dsimp [c, α, β] at *
    linarith
  linarith

end Unification.OmegaNetworks.States.AdditiveCone
