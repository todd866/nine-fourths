import Unification.ZetaHorizon.ReciprocalSextic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-!
# Newton power sums, Mobius closed-point counts, and finite-record horizons

Connects the computable Newton power-sum recurrence `powerSum q a b c j` directly to the
actual complex roots `α : Fin 6 → ℂ` of `sexticPoly q a b c`, defines the closed-point
count numerator `closedPointNum` via `ArithmeticFunction.moebius`, states the exact
finite-record horizon predicate `IsExactHorizon q h`, and proves the finite-box reduction
and sign-reflection symmetry.
-/

namespace Unification.ZetaHorizon

open Polynomial BigOperators

/-- Newton power sums `S_j = ∑_{i=1}^6 α_i^j` of the roots of
`P(u) = u^6 + a u^5 + b u^4 + c u^3 + q b u^2 + q^2 a u + q^3`. -/
def powerSum (q : ℕ) (a b c : ℤ) : ℕ → ℤ
  | 0 => 6
  | 1 => -a
  | 2 => -a * powerSum q a b c 1 - 2 * b
  | 3 => -a * powerSum q a b c 2 - b * powerSum q a b c 1 - 3 * c
  | 4 => -a * powerSum q a b c 3 - b * powerSum q a b c 2 - c * powerSum q a b c 1 -
      4 * (q : ℤ) * b
  | 5 => -a * powerSum q a b c 4 - b * powerSum q a b c 3 - c * powerSum q a b c 2 -
      (q : ℤ) * b * powerSum q a b c 1 - 5 * (q : ℤ) ^ 2 * a
  | n + 6 =>
      -(a * powerSum q a b c (n + 5) +
        b * powerSum q a b c (n + 4) +
        c * powerSum q a b c (n + 3) +
        (q : ℤ) * b * powerSum q a b c (n + 2) +
        (q : ℤ) ^ 2 * a * powerSum q a b c (n + 1) +
        (q : ℤ) ^ 3 * powerSum q a b c n)

@[simp] theorem powerSum_zero (q : ℕ) (a b c : ℤ) : powerSum q a b c 0 = 6 := rfl
@[simp] theorem powerSum_one (q : ℕ) (a b c : ℤ) : powerSum q a b c 1 = -a := rfl

theorem powerSum_two (q : ℕ) (a b c : ℤ) : powerSum q a b c 2 = a ^ 2 - 2 * b := by
  simp only [powerSum]; ring

theorem powerSum_three (q : ℕ) (a b c : ℤ) :
    powerSum q a b c 3 = -a ^ 3 + 3 * a * b - 3 * c := by
  simp only [powerSum]; ring

theorem powerSum_four (q : ℕ) (a b c : ℤ) :
    powerSum q a b c 4 = a ^ 4 - 4 * a ^ 2 * b + 2 * b ^ 2 + 4 * a * c - 4 * (q : ℤ) * b := by
  simp only [powerSum]; ring

/-- Every `sexticPoly` splits over `ℂ` into six linear factors. -/
theorem exists_complex_roots_sexticPoly (q : ℕ) (a b c : ℤ) :
    ∃ α : Fin 6 → ℂ,
      (sexticPoly q a b c).map (Int.castRingHom ℂ) = ∏ i : Fin 6, (X - C (α i)) := by
  let Pc : ℂ[X] := (sexticPoly q a b c).map (Int.castRingHom ℂ)
  have hPm : (sexticPoly q a b c).Monic := by
    unfold sexticPoly
    monicity!
  have hPc_monic : Pc.Monic := hPm.map _
  have hPd : (sexticPoly q a b c).natDegree = 6 := by
    unfold sexticPoly
    compute_degree!
  have hPc_deg : Pc.natDegree = 6 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hPd]
  have hsplit : Pc.Splits := IsAlgClosed.splits Pc
  have hcard : Pc.roots.card = 6 := by
    rw [hsplit.natDegree_eq_card_roots.symm, hPc_deg]
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPc_monic
    (by rw [hcard, hPc_deg])
  obtain ⟨l, hl⟩ := Quotient.exists_rep Pc.roots
  have hlen : l.length = 6 := by
    simpa [← hl] using hcard
  refine ⟨fun i ↦ l[i.val]'(by omega), ?_⟩
  change Pc = _
  rw [← hprod, ← hl]
  change (Multiset.map (fun r : ℂ ↦ X - C r) (⟦l⟧ : Multiset ℂ)).prod = _
  have hlist_prod : Multiset.map (fun r : ℂ ↦ X - C r) (⟦l⟧ : Multiset ℂ) =
      (⟦l.map (fun r : ℂ ↦ X - C r)⟧ : Multiset ℂ[X]) := rfl
  rw [hlist_prod]
  change (l.map (fun r : ℂ ↦ X - C r)).prod = _
  rw [Fin.prod_univ_six]
  match l, hlen with
  | [r0, r1, r2, r3, r4, r5], _ =>
    simp [List.prod_cons, mul_assoc]

/-- The computable recurrence `powerSum q a b c j` equals the exact sum of `j`-th powers
of the six complex roots of `sexticPoly q a b c`. -/
theorem powerSum_eq_root_sum (q : ℕ) (a b c : ℤ) (α : Fin 6 → ℂ)
    (hprod : (sexticPoly q a b c).map (Int.castRingHom ℂ) = ∏ i : Fin 6, (X - C (α i))) :
    ∀ j : ℕ, (powerSum q a b c j : ℂ) = ∑ i : Fin 6, (α i) ^ j := by
  let Pc : ℂ[X] := (sexticPoly q a b c).map (Int.castRingHom ℂ)
  -- Extract Vieta formulas by comparing coefficients of `Pc` and `∏ (X - C (α i))`.
  have hcoeff : ∀ k : ℕ,
      Pc.coeff k =
        ((X - C (α 0)) * (X - C (α 1)) * (X - C (α 2)) *
         (X - C (α 3)) * (X - C (α 4)) * (X - C (α 5))).coeff k := by
    intro k
    have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff k) hprod
    simpa [Pc, Fin.prod_univ_six, mul_assoc] using h1
  have hPc_coeff : ∀ k, Pc.coeff k = (((sexticPoly q a b c).coeff k : ℤ) : ℂ) := by
    intro k
    simp [Pc]
  have hc5 := hcoeff 5
  have hc4 := hcoeff 4
  have hc3 := hcoeff 3
  have hc2 := hcoeff 2
  have hc1 := hcoeff 1
  have hc0 := hcoeff 0
  rw [hPc_coeff] at hc5 hc4 hc3 hc2 hc1 hc0
  have hsc5 : (sexticPoly q a b c).coeff 5 = a := by
    simp only [sexticPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hsc4 : (sexticPoly q a b c).coeff 4 = b := by
    simp only [sexticPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hsc3 : (sexticPoly q a b c).coeff 3 = c := by
    simp only [sexticPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hsc2 : (sexticPoly q a b c).coeff 2 = (q : ℤ) * b := by
    simp only [sexticPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hsc1 : (sexticPoly q a b c).coeff 1 = (q : ℤ) ^ 2 * a := by
    simp only [sexticPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hsc0 : (sexticPoly q a b c).coeff 0 = (q : ℤ) ^ 3 := by
    simp only [sexticPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  rw [hsc5] at hc5; rw [hsc4] at hc4; rw [hsc3] at hc3
  rw [hsc2] at hc2; rw [hsc1] at hc1; rw [hsc0] at hc0
  -- Expand the right-hand coefficients explicitly in `α 0, ..., α 5`.
  have hexpand : ∀ z : ℂ,
      (z - α 0) * (z - α 1) * (z - α 2) * (z - α 3) * (z - α 4) * (z - α 5) =
      z ^ 6 +
      (-(α 0 + α 1 + α 2 + α 3 + α 4 + α 5)) * z ^ 5 +
      (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 0 * α 4 + α 0 * α 5 +
       α 1 * α 2 + α 1 * α 3 + α 1 * α 4 + α 1 * α 5 +
       α 2 * α 3 + α 2 * α 4 + α 2 * α 5 +
       α 3 * α 4 + α 3 * α 5 + α 4 * α 5) * z ^ 4 +
      (-(α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 1 * α 4 + α 0 * α 1 * α 5 +
         α 0 * α 2 * α 3 + α 0 * α 2 * α 4 + α 0 * α 2 * α 5 +
         α 0 * α 3 * α 4 + α 0 * α 3 * α 5 + α 0 * α 4 * α 5 +
         α 1 * α 2 * α 3 + α 1 * α 2 * α 4 + α 1 * α 2 * α 5 +
         α 1 * α 3 * α 4 + α 1 * α 3 * α 5 + α 1 * α 4 * α 5 +
         α 2 * α 3 * α 4 + α 2 * α 3 * α 5 + α 2 * α 4 * α 5 +
         α 3 * α 4 * α 5)) * z ^ 3 +
      (α 0 * α 1 * α 2 * α 3 + α 0 * α 1 * α 2 * α 4 + α 0 * α 1 * α 2 * α 5 +
       α 0 * α 1 * α 3 * α 4 + α 0 * α 1 * α 3 * α 5 + α 0 * α 1 * α 4 * α 5 +
       α 0 * α 2 * α 3 * α 4 + α 0 * α 2 * α 3 * α 5 + α 0 * α 2 * α 4 * α 5 +
       α 0 * α 3 * α 4 * α 5 +
       α 1 * α 2 * α 3 * α 4 + α 1 * α 2 * α 3 * α 5 + α 1 * α 2 * α 4 * α 5 +
       α 1 * α 3 * α 4 * α 5 + α 2 * α 3 * α 4 * α 5) * z ^ 2 +
      (-(α 0 * α 1 * α 2 * α 3 * α 4 + α 0 * α 1 * α 2 * α 3 * α 5 +
         α 0 * α 1 * α 2 * α 4 * α 5 + α 0 * α 1 * α 3 * α 4 * α 5 +
         α 0 * α 2 * α 3 * α 4 * α 5 + α 1 * α 2 * α 3 * α 4 * α 5)) * z +
      (α 0 * α 1 * α 2 * α 3 * α 4 * α 5) := fun z ↦ by ring
  have hpoly_eq :
      (X - C (α 0)) * (X - C (α 1)) * (X - C (α 2)) *
      (X - C (α 3)) * (X - C (α 4)) * (X - C (α 5)) =
      X ^ 6 +
      C (-(α 0 + α 1 + α 2 + α 3 + α 4 + α 5)) * X ^ 5 +
      C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 0 * α 4 + α 0 * α 5 +
         α 1 * α 2 + α 1 * α 3 + α 1 * α 4 + α 1 * α 5 +
         α 2 * α 3 + α 2 * α 4 + α 2 * α 5 +
         α 3 * α 4 + α 3 * α 5 + α 4 * α 5) * X ^ 4 +
      C (-(α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 1 * α 4 + α 0 * α 1 * α 5 +
           α 0 * α 2 * α 3 + α 0 * α 2 * α 4 + α 0 * α 2 * α 5 +
           α 0 * α 3 * α 4 + α 0 * α 3 * α 5 + α 0 * α 4 * α 5 +
           α 1 * α 2 * α 3 + α 1 * α 2 * α 4 + α 1 * α 2 * α 5 +
           α 1 * α 3 * α 4 + α 1 * α 3 * α 5 + α 1 * α 4 * α 5 +
           α 2 * α 3 * α 4 + α 2 * α 3 * α 5 + α 2 * α 4 * α 5 +
           α 3 * α 4 * α 5)) * X ^ 3 +
      C (α 0 * α 1 * α 2 * α 3 + α 0 * α 1 * α 2 * α 4 + α 0 * α 1 * α 2 * α 5 +
         α 0 * α 1 * α 3 * α 4 + α 0 * α 1 * α 3 * α 5 + α 0 * α 1 * α 4 * α 5 +
         α 0 * α 2 * α 3 * α 4 + α 0 * α 2 * α 3 * α 5 + α 0 * α 2 * α 4 * α 5 +
         α 0 * α 3 * α 4 * α 5 +
         α 1 * α 2 * α 3 * α 4 + α 1 * α 2 * α 3 * α 5 + α 1 * α 2 * α 4 * α 5 +
         α 1 * α 3 * α 4 * α 5 + α 2 * α 3 * α 4 * α 5) * X ^ 2 +
      C (-(α 0 * α 1 * α 2 * α 3 * α 4 + α 0 * α 1 * α 2 * α 3 * α 5 +
           α 0 * α 1 * α 2 * α 4 * α 5 + α 0 * α 1 * α 3 * α 4 * α 5 +
           α 0 * α 2 * α 3 * α 4 * α 5 + α 1 * α 2 * α 3 * α 4 * α 5)) * X +
      C (α 0 * α 1 * α 2 * α 3 * α 4 * α 5) := by
    apply Polynomial.funext
    intro z
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow]
    exact hexpand z
  rw [hpoly_eq] at hc5 hc4 hc3 hc2 hc1 hc0
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc5 hc4 hc3 hc2 hc1 hc0
  norm_num at hc5 hc4 hc3 hc2 hc1 hc0
  -- Every `α i` is a root of `sexticPoly q a b c`.
  have hroot : ∀ i : Fin 6,
      (α i) ^ 6 + (a : ℂ) * (α i) ^ 5 + (b : ℂ) * (α i) ^ 4 + (c : ℂ) * (α i) ^ 3 +
        ((q : ℂ) * (b : ℂ)) * (α i) ^ 2 + ((q : ℂ) ^ 2 * (a : ℂ)) * (α i) + (q : ℂ) ^ 3 = 0 := by
    intro i
    have hev := congrArg (Polynomial.eval (α i)) hprod
    have hzero : Polynomial.eval (α i) (∏ k : Fin 6, (X - C (α k))) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hzero] at hev
    have hlhs : Polynomial.eval (α i) ((sexticPoly q a b c).map (Int.castRingHom ℂ)) =
        aeval (α i) (sexticPoly q a b c) := by
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [hlhs, aeval_sexticPoly] at hev
    exact hev
  -- Strong induction on `j`.
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 =>
      simp [powerSum, Fin.sum_univ_six]
    | 1 =>
      simp only [powerSum, Int.cast_neg, Fin.sum_univ_six, pow_one]
      rw [hc5]
      ring
    | 2 =>
      have h1 := ih 1 (by omega)
      change ((-a * powerSum q a b c 1 - 2 * b : ℤ) : ℂ) = ∑ i : Fin 6, (α i) ^ 2
      push_cast
      rw [h1, hc5, hc4]
      simp only [Fin.sum_univ_six, pow_one]
      ring
    | 3 =>
      have h2 := ih 2 (by omega)
      have h1 := ih 1 (by omega)
      change ((-a * powerSum q a b c 2 - b * powerSum q a b c 1 - 3 * c : ℤ) : ℂ) =
        ∑ i : Fin 6, (α i) ^ 3
      push_cast
      rw [h2, h1, hc5, hc4, hc3]
      simp only [Fin.sum_univ_six, pow_one]
      ring
    | 4 =>
      have h3 := ih 3 (by omega)
      have h2 := ih 2 (by omega)
      have h1 := ih 1 (by omega)
      change ((-a * powerSum q a b c 3 - b * powerSum q a b c 2 - c * powerSum q a b c 1 -
        4 * (q : ℤ) * b : ℤ) : ℂ) = ∑ i : Fin 6, (α i) ^ 4
      push_cast
      rw [h3, h2, h1, mul_assoc (4 : ℂ), hc2, hc5, hc4, hc3]
      simp only [Fin.sum_univ_six, pow_one]
      ring
    | 5 =>
      have h4 := ih 4 (by omega)
      have h3 := ih 3 (by omega)
      have h2 := ih 2 (by omega)
      have h1 := ih 1 (by omega)
      change ((-a * powerSum q a b c 4 - b * powerSum q a b c 3 - c * powerSum q a b c 2 -
        (q : ℤ) * b * powerSum q a b c 1 - 5 * (q : ℤ) ^ 2 * a : ℤ) : ℂ) =
        ∑ i : Fin 6, (α i) ^ 5
      push_cast
      rw [h4, h3, h2, h1, mul_assoc (5 : ℂ), hc1, hc2, hc5, hc4, hc3]
      simp only [Fin.sum_univ_six, pow_one]
      ring
    | n + 6 =>
      have h5 := ih (n + 5) (by omega)
      have h4 := ih (n + 4) (by omega)
      have h3 := ih (n + 3) (by omega)
      have h2 := ih (n + 2) (by omega)
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      simp only [powerSum, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        Int.cast_pow]
      rw [h5, h4, h3, h2, h1, h0]
      have hsum : ∑ i : Fin 6, (α i) ^ n *
          ((α i) ^ 6 + (a : ℂ) * (α i) ^ 5 + (b : ℂ) * (α i) ^ 4 + (c : ℂ) * (α i) ^ 3 +
           ((q : ℂ) * (b : ℂ)) * (α i) ^ 2 + ((q : ℂ) ^ 2 * (a : ℂ)) * (α i) + (q : ℂ) ^ 3) = 0 :=
        Finset.sum_eq_zero (fun i _ ↦ by rw [hroot i, mul_zero])
      have hexp : ∀ i : Fin 6,
          (α i) ^ n *
          ((α i) ^ 6 + (a : ℂ) * (α i) ^ 5 + (b : ℂ) * (α i) ^ 4 + (c : ℂ) * (α i) ^ 3 +
           ((q : ℂ) * (b : ℂ)) * (α i) ^ 2 + ((q : ℂ) ^ 2 * (a : ℂ)) * (α i) + (q : ℂ) ^ 3) =
          (α i) ^ (n + 6) + (a : ℂ) * (α i) ^ (n + 5) + (b : ℂ) * (α i) ^ (n + 4) +
          (c : ℂ) * (α i) ^ (n + 3) + (q : ℂ) * (b : ℂ) * (α i) ^ (n + 2) +
          (q : ℂ) ^ 2 * (a : ℂ) * (α i) ^ (n + 1) + (q : ℂ) ^ 3 * (α i) ^ n := by
        intro i; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      linear_combination -hsum

/-- Negating `(a, c)` multiplies `S_j` by `(-1)^j`. -/
theorem powerSum_neg_symm (q : ℕ) (a b c : ℤ) :
    ∀ j : ℕ, powerSum q (-a) b (-c) j = (-1) ^ j * powerSum q a b c j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => simp [powerSum]
    | 1 => simp [powerSum]
    | 2 => simp only [powerSum]; ring
    | 3 => simp only [powerSum]; ring
    | 4 => simp only [powerSum]; ring
    | 5 => simp only [powerSum]; ring
    | n + 6 =>
      have h5 := ih (n + 5) (by omega)
      have h4 := ih (n + 4) (by omega)
      have h3 := ih (n + 3) (by omega)
      have h2 := ih (n + 2) (by omega)
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      simp only [powerSum, h5, h4, h3, h2, h1, h0]
      ring

/-- Mobius-inverted closed-point count numerator
`j * B_j = ∑_{m ∣ j} μ(j / m) * (q^m + 1 - S_m)`. -/
def closedPointNum (q : ℕ) (a b c : ℤ) (j : ℕ) : ℤ :=
  ∑ m ∈ Nat.divisors j,
    ArithmeticFunction.moebius (j / m) * ((q : ℤ) ^ m + 1 - powerSum q a b c m)

/-- Closed-point count `B_j` is a nonnegative integer (`j * B_j ≥ 0` and `j ∣ j * B_j`). -/
def ValidClosedPointCount (q : ℕ) (a b c : ℤ) (j : ℕ) : Prop :=
  0 ≤ closedPointNum q a b c j ∧ (j : ℤ) ∣ closedPointNum q a b c j

/-- The Hasse-Weil trace bound `S_j^2 ≤ 36 q^j` holds for all degrees `1 ≤ j ≤ h`. -/
def PassesTraceBound (q : ℕ) (a b c : ℤ) (h : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ h → (powerSum q a b c j) ^ 2 ≤ 36 * (q : ℤ) ^ j

/-- Both `S_j^2 ≤ 36 q^j` and `B_j ∈ ℤ_{≥ 0}` hold for all degrees `1 ≤ j ≤ h`. -/
def PassesRecord (q : ℕ) (a b c : ℤ) (h : ℕ) : Prop :=
  PassesTraceBound q a b c h ∧ ∀ j : ℕ, 1 ≤ j → j ≤ h → ValidClosedPointCount q a b c j

/-- Every integer triple passing the full record through degree `h` has all roots on `|α| = √q`. -/
def ForcesCriticalCircle (q h : ℕ) : Prop :=
  ∀ a b c : ℤ, PassesRecord q a b c h → OnCriticalCircle q a b c

/-- Stronger pure-trace forcing: `S_j^2 ≤ 36 q^j` alone through degree `h` forces `|α| = √q`. -/
def TraceForcesCriticalCircle (q h : ℕ) : Prop :=
  ∀ a b c : ℤ, PassesTraceBound q a b c h → OnCriticalCircle q a b c

/-- `h` is the exact minimal finite-record horizon forcing all reciprocal sextics onto `|α| = √q`. -/
def IsExactHorizon (q h : ℕ) : Prop :=
  ForcesCriticalCircle q h ∧ ∀ h' : ℕ, h' < h → ¬ ForcesCriticalCircle q h'

theorem traceForces_implies_forces {q h : ℕ} (ht : TraceForcesCriticalCircle q h) :
    ForcesCriticalCircle q h :=
  fun a b c hr ↦ ht a b c hr.1

theorem passesRecord_mono {q : ℕ} {a b c : ℤ} {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂)
    (h : PassesRecord q a b c h₂) : PassesRecord q a b c h₁ :=
  ⟨fun j hj1 hj2 ↦ h.1 j hj1 (le_trans hj2 hle),
   fun j hj1 hj2 ↦ h.2 j hj1 (le_trans hj2 hle)⟩

theorem not_forces_of_witness {q h : ℕ} {a b c : ℤ}
    (hpass : PassesRecord q a b c h) (hoff : ¬ OnCriticalCircle q a b c) :
    ∀ h' : ℕ, h' ≤ h → ¬ ForcesCriticalCircle q h' := by
  intro h' hh' hforce
  exact hoff (hforce a b c (passesRecord_mono hh' hpass))

/-- Sign-reflection symmetry of `PassesTraceBound`. -/
theorem passesTraceBound_neg_symm (q : ℕ) (a b c : ℤ) (h : ℕ) :
    PassesTraceBound q (-a) b (-c) h ↔ PassesTraceBound q a b c h := by
  have hsq : ∀ j : ℕ, (powerSum q (-a) b (-c) j) ^ 2 = (powerSum q a b c j) ^ 2 := by
    intro j
    rw [powerSum_neg_symm, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    simp
  constructor <;> intro hp j hj1 hj2
  · rw [← hsq j]; exact hp j hj1 hj2
  · rw [hsq j]; exact hp j hj1 hj2

/-- The first three trace bounds confine `(a, b, c)` to an explicit finite box. -/
theorem passesTraceBound_box {q h : ℕ} {a b c : ℤ} (hh : 3 ≤ h)
    (hp : PassesTraceBound q a b c h) :
    a ^ 2 ≤ 36 * (q : ℤ) ∧
    (a ^ 2 - 2 * b) ^ 2 ≤ 36 * (q : ℤ) ^ 2 ∧
    (-a ^ 3 + 3 * a * b - 3 * c) ^ 2 ≤ 36 * (q : ℤ) ^ 3 := by
  have h1 := hp 1 (by omega) (by omega)
  have h2 := hp 2 (by omega) (by omega)
  have h3 := hp 3 (by omega) (by omega)
  rw [powerSum_one] at h1
  rw [powerSum_two] at h2
  rw [powerSum_three] at h3
  refine ⟨by simpa using h1, h2, h3⟩

/-- Linear-time sliding-window evaluator for `powerSum q a b c j` (`j ≥ 6`),
keeping `(S_{k}, S_{k-1}, S_{k-2}, S_{k-3}, S_{k-4}, S_{k-5})`. -/
def powerSumWindow (q : ℕ) (a b c : ℤ) : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 =>
    let s0 : ℤ := 6
    let s1 : ℤ := -a
    let s2 : ℤ := a * a - 2 * b
    let s3 : ℤ := -a * s2 - b * s1 - 3 * c
    let s4 : ℤ := -a * s3 - b * s2 - c * s1 - 4 * (q : ℤ) * b
    let s5 : ℤ := -a * s4 - b * s3 - c * s2 - (q : ℤ) * b * s1 - 5 * (q : ℤ) ^ 2 * a
    (s5, s4, s3, s2, s1, s0)
  | n + 1 =>
    let (s5, s4, s3, s2, s1, s0) := powerSumWindow q a b c n
    let s6 := -(a * s5 + b * s4 + c * s3 + (q : ℤ) * b * s2 +
                (q : ℤ) ^ 2 * a * s1 + (q : ℤ) ^ 3 * s0)
    (s6, s5, s4, s3, s2, s1)

theorem powerSumWindow_spec (q : ℕ) (a b c : ℤ) :
    ∀ n : ℕ, powerSumWindow q a b c n =
      (powerSum q a b c (n + 5), powerSum q a b c (n + 4), powerSum q a b c (n + 3),
       powerSum q a b c (n + 2), powerSum q a b c (n + 1), powerSum q a b c n) := by
  intro n
  induction n with
  | zero =>
    simp only [powerSumWindow, powerSum]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))) <;> ring
  | succ n ih =>
    simp only [powerSumWindow, ih]
    rfl

end Unification.ZetaHorizon

#print axioms Unification.ZetaHorizon.exists_complex_roots_sexticPoly
#print axioms Unification.ZetaHorizon.powerSum_eq_root_sum
#print axioms Unification.ZetaHorizon.powerSum_neg_symm
#print axioms Unification.ZetaHorizon.traceForces_implies_forces
#print axioms Unification.ZetaHorizon.passesRecord_mono
#print axioms Unification.ZetaHorizon.not_forces_of_witness
#print axioms Unification.ZetaHorizon.passesTraceBound_neg_symm
#print axioms Unification.ZetaHorizon.passesTraceBound_box
#print axioms Unification.ZetaHorizon.powerSumWindow_spec
