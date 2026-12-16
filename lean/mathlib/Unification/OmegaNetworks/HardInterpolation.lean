-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardRound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring

section
/-!
# Translation of a contraction at a nilpotent parameter

The negative binomial expansion truncates because the parameter is nilpotent.
All coefficients are integral and the proof uses no division.
-/

namespace Unification.OmegaNetworks.Sphere

open Finset

variable {R : Type*} [CommRing R]

private theorem negative_binomial (x : R) (N : ℕ) (hx : x ^ N = 0) (q : ℕ) :
    (∑ j ∈ range N, x ^ j * (j + q).choose q) * (1 - x) ^ (q + 1) = 1 := by
  induction q with
  | zero => simpa [hx] using geom_sum_mul_neg x N
  | succ q ih =>
    let h (j : ℕ) := x ^ j * (j + q).choose (q + 1)
    have recu : (∑ j ∈ range N, x ^ j * (j + (q + 1)).choose (q + 1)) * (1 - x) =
        ∑ j ∈ range N, x ^ j * (j + q).choose q := by
      apply sub_eq_zero.mp
      rw [sum_mul, ← sum_sub_distrib]
      calc
        _ = ∑ j ∈ range N, (h j - h (j + 1)) := by
          apply sum_congr rfl
          intro j _
          unfold h
          rw [show j + 1 + q = j + (q + 1) by omega, ← Nat.add_assoc,
            Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
        _ = h 0 - h N := sum_range_sub' _ _
        _ = 0 := by simp [h, hx]
    rw [pow_succ', ← mul_assoc, recu, ih]

/-- Translation of the mode at the moving point against one fixed spectator. -/
theorem kernel_translate (u z a : R) (N m n : ℕ) (hu : u ^ N = 0) :
    (∑ f ∈ range N, u ^ (2 * f + 1) * (f.choose m : R) * ((f + n).choose n : R) * z ^ (f + n + 1) * a ^ (f - m)) *
        (1 - a * u ^ 2 * z) ^ (m + n + 1) = u ^ (2 * m + 1) * ((m + n).choose n : R) * z ^ (m + n + 1) := by
  let g (f : ℕ) := u ^ (2 * f + 1) * (f.choose m : R) * ((f + n).choose n : R) * z ^ (f + n + 1) * a ^ (f - m)
  have head : ∑ f ∈ range m, g f = 0 := by
    apply sum_eq_zero
    intro f hf
    simp [g, Nat.choose_eq_zero_of_lt (mem_range.mp hf)]
  have tail : ∑ j ∈ range m, g (N + j) = 0 := by
    apply sum_eq_zero
    intro j _
    unfold g
    rw [pow_eq_zero_of_le (by omega : N ≤ 2 * (N + j) + 1) hu]
    simp
  have shift : ∑ f ∈ range N, g f = ∑ j ∈ range N, g (m + j) := by
    rw [← add_zero (∑ f ∈ range N, g f), ← tail, ← sum_range_add, Nat.add_comm N m,
      sum_range_add, head, zero_add]
  let c := u ^ (2 * m + 1) * ((m + n).choose n : R) * z ^ (m + n + 1)
  have term (j : ℕ) : g (m + j) = c * ((a * u ^ 2 * z) ^ j * (j + (m + n)).choose (m + n)) := by
    have hc : (m + j).choose m * (m + j + n).choose n =
        (m + n).choose n * (j + (m + n)).choose (m + n) := by
      rw [show j + (m + n) = m + j + n by omega, Nat.mul_comm ((m + n).choose n),
        Nat.choose_mul (Nat.le_add_left n m)]
      simp [Nat.mul_comm]
    unfold g c
    rw [mul_assoc (u ^ _), ← Nat.cast_mul, hc, Nat.cast_mul,
      show 2 * (m + j) + 1 = 2 * m + 1 + 2 * j by omega, show m + j + n + 1 = m + n + 1 + j by omega,
      pow_add u (2 * m + 1), pow_add z (m + n + 1), mul_pow, mul_pow, pow_mul, Nat.add_sub_cancel_left]
    ring
  have hx : (a * u ^ 2 * z) ^ N = 0 := by
    rw [mul_pow, mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega : N ≤ 2 * N) hu, mul_zero, zero_mul]
  change (∑ f ∈ range N, g f) * _ = c
  rw [shift]
  simp_rw [term]
  rw [← mul_sum, mul_assoc, negative_binomial _ _ hx, mul_one]

end Unification.OmegaNetworks.Sphere
end

section
/-!
# The two binomial transforms at the middle site

Binomial convolution and a finite difference of binomial coefficients give integral identities, valid also after reduction modulo two.
-/

namespace Unification.OmegaNetworks.Sphere

open Finset

theorem binom_forward (K : Type*) [CommRing K] (m b : ℕ) :
    (∑ f ∈ range (m + 1), (m.choose f : K) * b.choose f) = (b + m).choose m := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  apply sum_congr rfl
  intro f hf
  rw [Nat.choose_symm (mem_range_succ_iff.mp hf), Nat.cast_mul, mul_comm]

/-- A signed difference raises the offset of the lower binomial index by one. -/
theorem binom_difference (K : Type*) [CommRing K] (m b d : ℕ) :
    (∑ f ∈ range (m + 1), (m.choose f : K) * ((-1) ^ f * (b + f).choose (f + d))) =
      (-1 : K) ^ m * b.choose (m + d) := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    rw [sum_choose_succ_mul (fun f _ => (-1 : K) ^ f * (b + f).choose (f + d)) m,
      ← sum_add_distrib]
    calc
      _ = -(∑ f ∈ range (m + 1), (m.choose f : K) * ((-1) ^ f * (b + f).choose (f + (d + 1)))) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro f _
        rw [show f + 1 + d = (f + d) + 1 by omega, ← Nat.add_assoc b f 1, Nat.choose_succ_succ,
          Nat.cast_add, pow_succ, ← Nat.add_assoc f d 1]
        ring
      _ = _ := by rw [ih, pow_succ, show m + 1 + d = m + (d + 1) by omega]; ring

theorem binom_backward (K : Type*) [CommRing K] (m b : ℕ) :
    (∑ f ∈ range (m + 1), (-1 : K) ^ f * m.choose f * (b + f).choose f) =
      (-1 : K) ^ m * b.choose m := by
  simpa only [Nat.add_zero, mul_left_comm, mul_assoc] using binom_difference K m b 0

end Unification.OmegaNetworks.Sphere
end

section
/-!
# The three-point fermion kernel

The points are zero, one and infinity. The infinity pairing uses the
ordinary dual basis, with no factor of a square root of minus one.
`dual` denotes a triangular change of modes at the middle point.
-/

namespace Unification.OmegaNetworks.Sphere

abbrev Mode (r : ℕ) := Fin r × ℕ

/-- Twice the energy of a word of generators. -/
def energy {r : ℕ} (x : List (Mode r)) : ℕ :=
  (x.map fun i => 2 * i.2 + 1).sum

inductive Chart
  | origin | middle | dual | infinity
  deriving DecidableEq

def Chart.reflect : Chart → Chart
  | .origin => .infinity
  | .middle => .dual
  | .dual => .middle
  | .infinity => .origin

abbrev Mark (r : ℕ) := Chart × Mode r

variable (R : Type*) [CommRing R] {r : ℕ}

private def near (l m : ℕ) : R := (-1) ^ m * (l + m).choose m

private def kernel (s t : Chart) (l m : ℕ) : R :=
  match s, t with
  | .origin, .middle => near R l m
  | .middle, .origin => -near R m l
  | .origin, .infinity => if l = m then 1 else 0
  | .infinity, .origin => -(if l = m then 1 else 0)
  | .middle, .infinity => m.choose l
  | .infinity, .middle => -(l.choose m : R)
  | .origin, .dual => l.choose m
  | .dual, .origin => -(m.choose l : R)
  | .dual, .infinity => near R m l
  | .infinity, .dual => -near R l m
  | _, _ => 0

def pairing (x y : Mark r) : R :=
  if x.2.1 = y.2.1 then kernel R x.1 y.1 x.2.2 y.2.2 else 0

theorem pairing_self (x : Mark r) : pairing R x x = 0 := by
  obtain ⟨s, x⟩ := x
  cases s <;> simp [pairing, kernel]

theorem pairing_skew (x y : Mark r) : pairing R y x = -pairing R x y := by
  obtain ⟨s, i, l⟩ := x
  obtain ⟨t, j, m⟩ := y
  by_cases h : i = j
  · subst j
    cases s <;> cases t <;> simp [pairing, kernel, eq_comm]
  · simp [pairing, h, Ne.symm h]

def reflect (x : Mark r) : Mark r := (x.1.reflect, x.2)

theorem pairing_reflect (x y : Mark r) :
    pairing R (reflect x) (reflect y) = -pairing R x y := by
  obtain ⟨s, i, l⟩ := x
  obtain ⟨t, j, m⟩ := y
  by_cases h : i = j
  · subst j
    cases s <;> cases t <;> simp [pairing, kernel, reflect, Chart.reflect] <;> rfl
  · simp [pairing, reflect, h]

def lower (m f : ℕ) : R := (-1) ^ m * m.choose f

/-- The reflected modes are integral combinations of modes of no greater
energy. Both binomial identities hold after reduction in any characteristic. -/
theorem pairing_lower (x : Mode r) (y : Mark r) :
    pairing R (.dual, x) y = ∑ f ∈ Finset.range (x.2 + 1),
      lower R x.2 f * pairing R (.middle, x.1, f) y := by
  obtain ⟨i, m⟩ := x
  obtain ⟨t, j, b⟩ := y
  by_cases h : i = j
  · subst j
    cases t <;> simp only [pairing, kernel, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · simp only [near, lower]
      have he (f : ℕ) :
          (-1 : R) ^ m * m.choose f * -((-1) ^ f * (b + f).choose f) =
            -((-1) ^ m) * ((-1) ^ f * m.choose f * (b + f).choose f) := by ring
      simp_rw [he]
      rw [← Finset.mul_sum, binom_backward, neg_mul, ← mul_assoc, ← mul_pow]
      simp
    · simp only [near, lower, mul_assoc, ← Finset.mul_sum, binom_forward]
  · simp [pairing, h]

end Unification.OmegaNetworks.Sphere
end

section
/-!
# The sphere kernel and motion of one site

A mode contraction is polynomial in the reciprocal separation. For a
nilpotent displacement `u²`, the translated separation can be inverted
exactly by a finite geometric sum.
-/

namespace Unification.OmegaNetworks.Sphere

open Finset

variable {R : Type*} [CommRing R] {F : Type*} [Field F] {r : ℕ}

def coeff (x y : Mode r) (z : R) : R :=
  if x.1 = y.1 then (-1) ^ y.2 * (x.2 + y.2).choose y.2 * z ^ (x.2 + y.2 + 1) else 0

def shift (u z : R) (N : ℕ) := z * ∑ i ∈ range N, (u ^ 2 * z) ^ i

def shifted (u z a : R) (N : ℕ) := z * ∑ i ∈ range N, (a * u ^ 2 * z) ^ i

abbrev Site (F : Type*) (r : ℕ) := F × Mode r

def fieldKernel (x y : Site F r) : F := coeff x.2 y.2 (y.1 - x.1)⁻¹

theorem coeff_skew (x y : Mode r) (z : R) : coeff y x (-z) = -coeff x y z := by
  unfold coeff
  by_cases h : x.1 = y.1
  · rw [ite_eq_left h.symm, ite_eq_left h, Nat.add_comm y.2 x.2, Nat.choose_symm_add, neg_pow z]
    have hs : (-1 : R) ^ x.2 * (-1) ^ (x.2 + y.2 + 1) = -(-1) ^ y.2 := by
      rw [pow_succ, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]
      simp
    rw [mul_mul_mul_comm, hs, neg_mul, mul_assoc]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, neg_zero]

theorem fieldKernel_skew (x y : Site F r) : fieldKernel y x = -fieldKernel x y := by
  unfold fieldKernel
  rw [← neg_sub y.1 x.1, inv_neg, coeff_skew]

theorem fieldKernel_self (x : Site F r) : fieldKernel x x = 0 := by
  simp [fieldKernel, coeff, pow_succ]

private theorem geom_inv (u z a : R) (N : ℕ) (hu : u ^ N = 0) :
    (∑ i ∈ range N, (a * u ^ 2 * z) ^ i) * (1 - a * u ^ 2 * z) = 1 := by
  rw [geom_sum_mul_neg, mul_pow, mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega : N ≤ 2 * N) hu,
    mul_zero, zero_mul, sub_zero]

theorem shifted_mul (u z a : R) (N : ℕ) (hu : u ^ N = 0) : shifted u z a N * (1 - a * u ^ 2 * z) = z := by
  rw [shifted, mul_assoc, geom_inv u z a N hu, mul_one]

/-- Expand the moving mode at the center, with its doubled-energy weight. -/
theorem coeff_shifted (u z a : R) (N : ℕ) (hu : u ^ N = 0) (x y : Mode r) :
    u ^ (2 * x.2 + 1) * coeff x y (shifted u z a N) =
      ∑ f ∈ range N, u ^ (2 * f + 1) * (f.choose x.2 : R) * a ^ (f - x.2) * coeff (x.1, f) y z := by
  by_cases h : x.1 = y.1
  · let G := ∑ i ∈ range N, (a * u ^ 2 * z) ^ i
    let d := x.2 + y.2 + 1
    have hi : (1 - a * u ^ 2 * z) ^ d * G ^ d = 1 := by
      rw [← mul_pow, mul_comm, geom_inv u z a N hu, one_pow]
    let T := ∑ f ∈ range N, u ^ (2 * f + 1) * (f.choose x.2 : R) * (f + y.2).choose y.2 * z ^ (f + y.2 + 1) * a ^ (f - x.2)
    have ht : T * (1 - a * u ^ 2 * z) ^ d = u ^ (2 * x.2 + 1) * ((x.2 + y.2).choose y.2 : R) * z ^ d :=
      kernel_translate u z a N x.2 y.2 hu
    simp only [coeff, ite_eq_left h]
    calc
      _ = (-1) ^ y.2 * ((u ^ (2 * x.2 + 1) * ((x.2 + y.2).choose y.2 : R) * z ^ d) * G ^ d) := by
        unfold shifted G d
        rw [mul_pow]
        ring
      _ = (-1) ^ y.2 * T := by rw [← ht, mul_assoc T, hi, mul_one]
      _ = _ := by
        unfold T
        rw [mul_sum]
        apply sum_congr rfl
        intro f _
        ring
  · simp [coeff, h]

theorem coeff_shift (u z : R) (N : ℕ) (hu : u ^ N = 0) (x y : Mode r) :
    u ^ (2 * x.2 + 1) * coeff x y (shift u z N) =
      ∑ f ∈ range N, (u ^ (2 * f + 1) * (f.choose x.2 : R)) * coeff (x.1, f) y z := by
  simpa only [shift, shifted, one_mul, one_pow, mul_one] using coeff_shifted u z 1 N hu x y

theorem shift_mul (u z : R) (N : ℕ) (hu : u ^ N = 0) : shift u z N * (1 - u ^ 2 * z) = z := by
  simpa only [shift, shifted, one_mul] using shifted_mul u z 1 N hu

/-- Composing displacements of the reciprocal separation adds their offsets. -/
theorem shifted_add (u z a b : R) (N : ℕ) (hu : u ^ N = 0) :
    shifted u (shifted u z a N) b N = shifted u z (a + b) N := by
  let z' := shifted u z a N
  have ha : z' * (1 - a * u ^ 2 * z) = z := shifted_mul _ _ _ _ hu
  have hprod : (1 - b * u ^ 2 * z') * (1 - a * u ^ 2 * z) = 1 - (a + b) * u ^ 2 * z := by
    rw [sub_mul, one_mul, mul_assoc (b * u ^ 2), ha]
    ring
  have hab : shifted u z' b N * (1 - (a + b) * u ^ 2 * z) = z := by
    rw [← hprod, ← mul_assoc, shifted_mul _ _ _ _ hu, ha]
  let G := ∑ i ∈ range N, ((a + b) * u ^ 2 * z) ^ i
  change shifted u z' b N = z * G
  rw [← hab, mul_assoc, mul_comm (1 - _) G, geom_inv u z (a + b) N hu, mul_one]

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Interpolation at auxiliary marks

Clearing common denominators converts vanishing at the auxiliary marks to
a polynomial identity. Evaluating it at a pole of maximal order isolates
one coefficient. This argument works in every characteristic.
-/

namespace Unification.OmegaNetworks.Sphere

open Finset Polynomial

variable {F A B : Type*} [Field F] [Fintype A]

theorem span_of_separates (v : B → A → F)
    (h : ∀ c : A → F, (∀ b, ∑ i, c i * v b i = 0) → c = 0) :
    Submodule.span F (Set.range v) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨φ, hφ, hz⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn)
    inferInstance
  let c i := φ (Pi.basisFun F A i)
  have he (x : A → F) : ∑ i, c i * x i = φ x := by
    conv_rhs => rw [← (Pi.basisFun F A).sum_repr x, map_sum]
    simp only [map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm, c]
  have hc : c = 0 := h c fun b => by
    rw [he, ← Submodule.mem_bot F, ← hz]
    exact ⟨v b, Submodule.subset_span ⟨b, rfl⟩, rfl⟩
  apply hφ
  apply LinearMap.ext
  intro x
  simp [← he, hc]

/-- The total pole order suffices, even if the bound varies by site. -/
theorem cauchy_span_degrees [Fintype B] (a : A ↪ F × ℕ) (z : B ↪ F)
    (V : Finset F) (q : F → ℕ) (hV : ∀ i, (a i).1 ∈ V) (ha : ∀ i, (a i).2 < q (a i).1)
    (hz : ∀ j i, z j ≠ (a i).1) (hcard : (∑ x ∈ V, q x) ≤ Fintype.card B) :
    Submodule.span F (Set.range (fun j i => (z j - (a i).1)⁻¹ ^ ((a i).2 + 1))) = ⊤ := by
  classical
  apply span_of_separates
  intro c hc
  by_contra hne
  let s := univ.filter fun i => c i ≠ 0
  have hs : s.Nonempty := by
    contrapose! hne
    funext i
    have : i ∉ s := by rw [hne]; simp
    simpa [s] using this
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun t => (a t).2) hs
  let d := Function.update q (a i).1 ((a i).2 + 1)
  have hdi : d (a i).1 = (a i).2 + 1 := Function.update_self _ _ _
  have hdq (x : F) : d x ≤ q x := by
    by_cases h : x = (a i).1
    · subst x; rw [hdi]; exact ha i
    · simp [d, h]
  let m j := d (a j).1 - ((a j).2 + 1)
  have hm (j : A) (hj : j ∈ s) : (a j).2 + 1 + m j = d (a j).1 := by
    apply Nat.add_sub_of_le
    by_cases h : (a j).1 = (a i).1
    · rw [h, hdi]; exact Nat.succ_le_succ (hmax j hj)
    · rw [show d (a j).1 = q (a j).1 from Function.update_of_ne h _ _]; exact ha j
  let p (j : A) := C (c j) * (X - C (a j).1) ^ (m j) *
    ∏ x ∈ V.erase (a j).1, (X - C x) ^ d x
  let P := ∑ j ∈ s, p j
  have hdeg (x : F) (k : ℕ) : ((X - C x) ^ k).natDegree = k := by
    rw [Polynomial.natDegree_pow, natDegree_X_sub_C, mul_one]
  have hpdeg (j : A) (hj : j ∈ s) : (p j).natDegree < ∑ x ∈ V, q x := calc
    _ ≤ m j + ∑ x ∈ V.erase (a j).1, d x := by
      apply natDegree_mul_le.trans
      apply Nat.add_le_add
      · exact (natDegree_C_mul_le _ _).trans_eq (hdeg _ _)
      · refine (natDegree_prod_le _ _).trans_eq ?_
        simp only [hdeg]
    _ < ∑ x ∈ V, d x := by
      rw [← add_sum_erase V d (hV j)]
      have := hm j hj
      omega
    _ ≤ _ := sum_le_sum fun x _ => hdq x
  have hd : P.natDegree < ∑ x ∈ V, q x := by
    have hb : P.natDegree ≤ (∑ x ∈ V, q x) - 1 :=
      natDegree_sum_le_of_forall_le _ _ (fun j hj => Nat.le_sub_one_of_lt (hpdeg j hj))
    have := hpdeg i hi
    omega
  have ev (x : F) (j : A) :
      (p j).eval x = c j * (x - (a j).1) ^ (m j) *
        ∏ y ∈ V.erase (a j).1, (x - y) ^ d y := by
    simp [p, eval_prod]
  have he (b : B) : P.eval (z b) = 0 := by
    have hc' : ∑ j ∈ s, c j * (z b - (a j).1)⁻¹ ^ ((a j).2 + 1) = 0 := by
      rw [← hc b]
      apply sum_subset (subset_univ _)
      intro j _ hj
      have : c j = 0 := by simpa [s] using hj
      simp [this]
    rw [show P = ∑ j ∈ s, p j from rfl, eval_finsetSum]
    calc
      _ = (∑ j ∈ s, c j * (z b - (a j).1)⁻¹ ^ ((a j).2 + 1)) *
          ∏ x ∈ V, (z b - x) ^ d x := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j hj
        have hp : (z b - (a j).1) ^ d (a j).1 =
            (z b - (a j).1) ^ ((a j).2 + 1) * (z b - (a j).1) ^ (m j) := by
          rw [← pow_add, hm j hj]
        rw [ev, ← mul_prod_erase V (fun x => (z b - x) ^ d x) (hV j), hp, inv_pow]
        simp only [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.mpr (hz b j)))]
      _ = 0 := by rw [hc', zero_mul]
  have hp := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P z.injective he (hd.trans_le hcard)
  have hv : P.eval (a i).1 = (p i).eval (a i).1 := by
    rw [show P = ∑ j ∈ s, p j from rfl, eval_finsetSum]
    apply sum_eq_single_of_mem i hi
    intro j hj hji
    rw [ev]
    by_cases h : (a j).1 = (a i).1
    · have hn : (a j).2 ≠ (a i).2 := fun he => hji (a.injective (Prod.ext h he))
      have hmj : m j ≠ 0 := by have := hm j hj; rw [h, hdi] at this; omega
      simp [h, hmj]
    · rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm h, hV i⟩) (by simp [hdi]), mul_zero]
  have hn : (p i).eval (a i).1 ≠ 0 := by
    rw [ev, show m i = 0 by simp [m, hdi], pow_zero, mul_one]
    refine mul_ne_zero (mem_filter.mp hi).2 (prod_ne_zero_iff.mpr ?_)
    intro x hx
    exact pow_ne_zero _ (sub_ne_zero.mpr (mem_erase.mp hx).1.symm)
  exact hn (by rw [← hv, hp, eval_zero])

/-- Sufficiently many pole-free evaluations span all covectors on distinct
pairs of a pole and a mode. The bound on the number of points is polynomial. -/
theorem cauchy_span [Fintype B] (a : A ↪ F × ℕ) (z : B ↪ F) (q : ℕ)
    (ha : ∀ i, (a i).2 < q) (hz : ∀ j i, z j ≠ (a i).1)
    (hcard : (1 + Fintype.card A) * q < Fintype.card B) :
    Submodule.span F (Set.range (fun j i => (z j - (a i).1)⁻¹ ^ ((a i).2 + 1))) = ⊤ := by
  classical
  let V := univ.image (fun i => (a i).1)
  apply cauchy_span_degrees a z V (fun _ => q) (fun j => mem_image_of_mem _ (mem_univ j)) ha hz
  simp only [sum_const, Nat.nsmul_eq_mul]
  exact (Nat.mul_le_mul_right q (card_image_le.trans (Nat.le_add_left _ _))).trans hcard.le

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Fermionic pairing sums

The recursion pairs the first generator with one of the remaining ones.
Moving the partner left by one position changes its sign. Cancellation
of repeated generators uses a square-zero contraction, even in characteristic two.
-/

namespace Unification.OmegaNetworks.Sphere

variable {α R : Type*} [CommRing R]

/-- Sum over deletions of one generator, with alternating signs. -/
def contract (f : α → R) (P : List α → R) : List α → R
  | [] => 0
  | x :: xs => f x * P xs - contract f (fun ys => P (x :: ys)) xs

@[simp] theorem contract_nil (f : α → R) (P : List α → R) : contract f P [] = 0 := rfl

theorem contract_cons (f : α → R) (P : List α → R) (x : α) (xs : List α) :
    contract f P (x :: xs) = f x * P xs - contract f (fun ys => P (x :: ys)) xs := rfl

theorem contract_congr {P Q : List α → R} (f : α → R) (xs : List α)
    (h : ∀ ys : List α, ys.length + 1 = xs.length → P ys = Q ys) :
    contract f P xs = contract f Q xs := by
  induction xs generalizing P Q with
  | nil => rfl
  | cons x xs ih =>
    rw [contract_cons, contract_cons, h xs rfl]
    congr 1
    apply ih
    intro ys hy
    exact h _ (by simp [hy])

private def wickAux (k : α → α → R) : ℕ → List α → R
  | _, [] => 1
  | 0, _ :: _ => 0
  | n + 1, x :: xs => contract (k x) (wickAux k n) xs

/-- The signed perfect matching sum in list order. -/
def wick (k : α → α → R) (xs : List α) : R := wickAux k xs.length xs

private theorem wickAux_eq (k : α → α → R) (n : ℕ) (xs : List α) (hn : xs.length ≤ n) :
    wickAux k n xs = wick k xs := by
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp [wickAux, wick]
    | cons x xs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [wick, List.length_cons, wickAux]
        apply contract_congr
        intro ys hy
        simp only [List.length_cons] at hn
        rw [ih n (by omega) ys (by omega), ih xs.length (by omega) ys (by omega)]

@[simp] theorem wick_nil (k : α → α → R) : wick k [] = 1 := rfl

theorem wick_cons (k : α → α → R) (x : α) (xs : List α) :
    wick k (x :: xs) = contract (k x) (wick k) xs := by
  change contract (k x) (wickAux k xs.length) xs = _
  exact contract_congr _ _ fun ys hy => wickAux_eq k _ ys (by omega)

@[simp] theorem contract_zero (f : α → R) (xs : List α) :
    contract f (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [contract_cons, ih]

theorem contract_scale (f : α → R) (P : List α → R) (c : R) (xs : List α) :
    contract f (fun ys => c * P ys) xs = c * contract f P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, ih (fun ys => P (x :: ys))]
    ring

theorem contract_sub (f : α → R) (P Q : List α → R) (xs : List α) :
    contract f (fun ys => P ys - Q ys) xs = contract f P xs - contract f Q xs := by
  induction xs generalizing P Q with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, contract_cons, ih (fun ys => P (x :: ys)) (fun ys => Q (x :: ys))]
    ring

private theorem contract_neg (f : α → R) (P : List α → R) (xs : List α) :
    contract f (fun ys => -P ys) xs = -contract f P xs := by
  simpa using contract_scale f P (-1) xs

private theorem contract_twice (f g : α → R) (P : List α → R) (x : α) (xs : List α) :
    contract f (contract g P) (x :: xs) =
      f x * contract g P xs - g x * contract f P xs +
        contract f (contract g (fun ys => P (x :: ys))) xs := by
  simp only [contract_cons, contract_sub, contract_scale]
  ring

theorem contract_square (f : α → R) (P : List α → R) (xs : List α) :
    contract f (contract f P) xs = 0 := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih => simp only [contract_twice, ih, sub_self, add_zero]

theorem contract_anticomm (f g : α → R) (P : List α → R) (xs : List α) :
    contract f (contract g P) xs = -contract g (contract f P) xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_twice, contract_twice, ih]; ring

variable {k : α → α → R}

theorem wick_odd {xs : List α} (h : xs.length % 2 = 1) : wick k xs = 0 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [wick_cons, ← contract_zero (k x) xs]
      apply contract_congr
      intro ys hy
      simp only [List.length_cons] at h hn
      exact ih ys.length (by omega) (by omega) rfl

private theorem wick_two (x y : α) (xs : List α) :
    wick k (x :: y :: xs) =
      k x y * wick k xs - contract (k x) (contract (k y) (wick k)) xs := by
  rw [wick_cons, contract_cons, show (fun ys => wick k (y :: ys)) = _ from funext (wick_cons k y)]

private theorem contract_swap (f : α → R) (P : List α → R) (x y : α) (p s : List α)
    (h : ∀ q : List α, q.length ≤ p.length → ∀ t, P (q ++ y :: x :: t) = -P (q ++ x :: y :: t)) :
    contract f P (p ++ y :: x :: s) = -contract f P (p ++ x :: y :: s) := by
  induction p generalizing P with
  | nil =>
    have e : (fun t => P (y :: x :: t)) = (fun t => -P (x :: y :: t)) :=
      funext (h [] le_rfl)
    simp only [List.nil_append, contract_cons, e, contract_neg]
    ring
  | cons z p ih =>
    have e := ih (fun t => P (z :: t)) (fun q hq t => h (z :: q) (by simpa using hq) t)
    simp only [List.cons_append, contract_cons, h p (by simp), e]
    ring

theorem wick_swap (skew : ∀ x y, k y x = -k x y) (p s : List α) (x y : α) :
    wick k (p ++ y :: x :: s) = -wick k (p ++ x :: y :: s) := by
  induction hn : p.length using Nat.strong_induction_on generalizing p s with
  | ind n ih =>
    cases p with
    | nil =>
      simp only [List.nil_append, wick_two]
      rw [skew x y, contract_anticomm]
      ring
    | cons z p =>
      simp only [List.cons_append, wick_cons]
      apply contract_swap
      intro q hq t
      exact ih q.length (by simp only [List.length_cons] at hn; omega) q t rfl

private theorem contract_repeat (f : α → R) (P : List α → R) (x : α) (p s : List α)
    (h : ∀ q : List α, q.length ≤ p.length → ∀ t, P (q ++ x :: x :: t) = 0) :
    contract f P (p ++ x :: x :: s) = 0 := by
  induction p generalizing P with
  | nil =>
    have e : (fun t => P (x :: x :: t)) = (fun _ => 0) := funext (h [] le_rfl)
    simp only [List.nil_append, contract_cons, e, contract_zero, sub_zero, sub_self]
  | cons z p ih =>
    have e := ih (fun t => P (z :: t)) (fun q hq t => h (z :: q) (by simpa using hq) t)
    simp only [List.cons_append, contract_cons, h p (by simp), e, mul_zero, sub_self]

private theorem wick_adjacent_repeat (diag : ∀ x, k x x = 0) (p s : List α) (x : α) :
    wick k (p ++ x :: x :: s) = 0 := by
  induction hn : p.length using Nat.strong_induction_on generalizing p s with
  | ind n ih =>
    cases p with
    | nil => simp only [List.nil_append, wick_two, diag, zero_mul, contract_square, sub_self]
    | cons z p =>
      simp only [List.cons_append, wick_cons]
      apply contract_repeat
      intro q hq t
      exact ih q.length (by simp only [List.length_cons] at hn; omega) q t rfl

private theorem wick_move (skew : ∀ x y, k y x = -k x y) (p q s : List α) (x : α) :
    wick k (p ++ x :: (q ++ s)) = (-1 : R) ^ q.length * wick k (p ++ (q ++ x :: s)) := by
  induction q generalizing p with
  | nil => simp
  | cons y q ih =>
    have e := ih (p ++ [y])
    simp only [List.append_assoc, List.singleton_append] at e
    rw [List.cons_append, wick_swap skew, e, List.length_cons, pow_succ, List.cons_append]
    ring

theorem wick_repeat (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    (p q s : List α) (x : α) :
    wick k (p ++ x :: (q ++ x :: s)) = 0 := by
  rw [wick_move skew, ← List.append_assoc, wick_adjacent_repeat diag, mul_zero]

theorem wick_swap_blocks (skew : ∀ x y, k y x = -k x y) (p a b s : List α) :
    wick k (p ++ a ++ b ++ s) =
      (-1 : R) ^ (a.length * b.length) * wick k (p ++ b ++ a ++ s) := by
  induction a generalizing p with
  | nil => simp
  | cons x a ih =>
    have e := ih (p ++ [x])
    simp only [List.append_assoc, List.singleton_append] at e
    simp only [List.cons_append] at e
    simp only [List.append_assoc, List.cons_append, List.length_cons, Nat.add_mul, one_mul, pow_add]
    rw [e, wick_move skew, mul_assoc]

/-- Reversing a list exchanges its first and last element, then its second
and penultimate element, and so on. -/
theorem wick_reverse_sign (skew : ∀ x y, k y x = -k x y) (p xs s : List α) :
    wick k (p ++ xs.reverse ++ s) = (-1 : R) ^ (xs.length / 2) * wick k (p ++ xs ++ s) := by
  match xs with
  | [] => simp
  | [_] => simp
  | x :: y :: zs =>
    have e := wick_swap_blocks skew p zs.reverse [y, x] s
    have t := wick_reverse_sign skew (p ++ [y, x]) zs s
    have signo : (-1 : R) ^ (zs.reverse.length * [y, x].length) = 1 := by
      change (-1 : R) ^ (zs.reverse.length * 2) = _
      rw [Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [signo, one_mul, t] at e
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, show (zs.length + 1 + 1) / 2 = zs.length / 2 + 1 by omega, pow_succ]
    rw [e, wick_swap skew]
    ring

private theorem contract_scale_left (f : α → R) (P : List α → R) (c : R) (xs : List α) :
    contract (fun y => c * f y) P xs = c * contract f P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_cons, contract_cons, ih]; ring

theorem wick_scale_kernel (k : α → α → R) (c : R) (xs : List α) :
    wick (fun x y => c * k x y) xs = c ^ (xs.length / 2) * wick k xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    match xs with
    | [] => subst n; simp
    | [x] => simp [wick_cons]
    | x :: y :: zs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons, contract_scale_left]
      have e : contract (k x) (wick (fun x y => c * k x y)) (y :: zs) =
          contract (k x) (fun us => c ^ (zs.length / 2) * wick k us) (y :: zs) := by
        apply contract_congr
        intro us hu
        simp only [List.length_cons] at hu
        exact ih zs.length (by omega) us (by omega)
      rw [e, contract_scale, show n / 2 = zs.length / 2 + 1 by omega, pow_succ', mul_assoc]

theorem wick_reverse (skew : ∀ x y, k y x = -k x y) (xs : List α) :
    wick k xs.reverse = wick (fun x y => -k x y) xs := by
  simpa using (wick_reverse_sign skew [] xs []).trans (by
    simpa using (wick_scale_kernel k (-1) xs).symm)

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Splitting a signed pairing sum

A partial matching contracts some pairs and applies a residual weight to
the unmatched generators in their original order. The decomposition only
uses commutative ring operations.
-/

namespace Unification.OmegaNetworks.Sphere

variable {α R : Type*} [CommRing R]

private def partialAux (k : α → α → R) : ℕ → (List α → R) → List α → R
  | 0, P, xs => P xs
  | _ + 1, P, [] => P []
  | n + 1, P, x :: xs => partialAux k n (fun ys => P (x :: ys)) xs +
      contract (k x) (partialAux k n P) xs

/-- Signed sum over partial matchings, weighted by the residual list. -/
def partialWick (k : α → α → R) (P : List α → R) (xs : List α) : R :=
  partialAux k xs.length P xs

private theorem partialAux_eq (k : α → α → R) (P : List α → R)
    (n : ℕ) (xs : List α) (hn : xs.length ≤ n) :
    partialAux k n P xs = partialWick k P xs := by
  induction n using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => cases n <;> rfl
    | cons x xs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [List.length_cons] at hn
        simp only [partialWick, List.length_cons, partialAux]
        rw [ih n (by omega) _ xs (by omega)]
        congr 1
        apply contract_congr
        intro ys hy
        rw [ih n (by omega) P ys (by omega), ih xs.length (by omega) P ys (by omega)]

@[simp] theorem partialWick_nil (k : α → α → R) (P : List α → R) :
    partialWick k P [] = P [] := rfl

theorem partialWick_cons (k : α → α → R) (P : List α → R) (x : α) (xs : List α) :
    partialWick k P (x :: xs) = partialWick k (fun ys => P (x :: ys)) xs +
      contract (k x) (partialWick k P) xs := by
  change partialWick k _ xs + contract (k x) (partialAux k xs.length P) xs = _
  congr 1
  exact contract_congr _ _ fun ys hy => partialAux_eq k _ _ ys (by omega)

private theorem contract_add (f : α → R) (P Q : List α → R) (xs : List α) :
    contract f (fun ys => P ys + Q ys) xs = contract f P xs + contract f Q xs := by
  induction xs generalizing P Q with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, contract_cons,
      ih (fun ys => P (x :: ys)) (fun ys => Q (x :: ys))]
    ring

private theorem contract_add_left (f g : α → R) (P : List α → R) (xs : List α) :
    contract (fun x => f x + g x) P xs = contract f P xs + contract g P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, contract_cons, ih]
    ring

theorem partialWick_linear (k : α → α → R) (P Q : List α → R) (c : R) (xs : List α) :
    partialWick k (fun t => c * P t - Q t) xs =
      c * partialWick k P xs - partialWick k Q xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P Q with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e := ih xs.length (by omega) (fun t => P (x :: t)) (fun t => Q (x :: t)) xs rfl
      have h : contract (k x) (partialWick k (fun t => c * P t - Q t)) xs =
          contract (k x) (fun t => c * partialWick k P t - partialWick k Q t) xs :=
        contract_congr _ _ fun t ht => ih t.length (by omega) P Q t rfl
      simp only [partialWick_cons, e, h, contract_sub, contract_scale]
      ring

/-- Deletion commutes with the partial matching sum because each contracted
pair crosses an unmatched generator with sign one. -/
theorem partialWick_contract (k : α → α → R) (f : α → R) (P : List α → R) (xs : List α) :
    partialWick k (contract f P) xs = contract f (partialWick k P) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e := ih xs.length (by omega) (fun t => P (x :: t)) xs rfl
      have h : contract (k x) (partialWick k (contract f P)) xs =
          contract (k x) (contract f (partialWick k P)) xs :=
        contract_congr _ _ fun t ht => ih t.length (by omega) P t rfl
      simp only [partialWick_cons, contract_cons, partialWick_linear, e, h, contract_add]
      rw [contract_anticomm]
      ring

/-- Choose which pairs use the first kernel. All other pairs use the second. -/
theorem wick_add (k l : α → α → R) (xs : List α) :
    wick (fun x y => k x y + l x y) xs = partialWick k (wick l) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e (f : α → R) : contract f (wick (fun x y => k x y + l x y)) xs =
          contract f (partialWick k (wick l)) xs :=
        contract_congr _ _ fun t ht => ih t.length (by omega) t rfl
      rw [wick_cons, partialWick_cons, contract_add_left, e, e,
        show (fun t => wick l (x :: t)) = _ from funext (wick_cons l x), partialWick_contract,
        add_comm]

theorem contract_vanish (f : α → R) (P : List α → R) (xs : List α)
    (h : ∀ x ∈ xs, f x = 0) : contract f P xs = 0 := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [contract_cons, h.1, zero_mul, ih _ h.2, sub_self]

theorem contract_append (f : α → R) (P : List α → R) (xs ys : List α)
    (h : ∀ y ∈ ys, f y = 0) :
    contract f P (xs ++ ys) = contract f (fun t => P (t ++ ys)) xs := by
  induction xs generalizing P with
  | nil => exact contract_vanish f P ys h
  | cons x xs ih => rw [List.cons_append, contract_cons, contract_cons, ih]; rfl

theorem contract_sublist_congr {P Q : List α → R} (f : α → R) (xs : List α)
    (h : ∀ ys : List α, ys.Sublist xs → ys.length + 1 = xs.length → P ys = Q ys) :
    contract f P xs = contract f Q xs := by
  induction xs generalizing P Q with
  | nil => rfl
  | cons x xs ih =>
    rw [contract_cons, contract_cons, h xs (by simp) rfl]
    congr 1
    apply ih
    intro ys hy he
    exact h _ (hy.cons_cons x) (by simp [he])

/-- When no contraction crosses a boundary, the two partial matchings
can be chosen independently. The remaining generators stay in site order. -/
theorem partialWick_append (k : α → α → R) (P : List α → R) (xs ys : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, k x y = 0) :
    partialWick k P (xs ++ ys) =
      partialWick k (fun s => partialWick k (fun t => P (s ++ t)) ys) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      simp only [List.forall_mem_cons] at h
      rw [List.cons_append, partialWick_cons, partialWick_cons,
        ih xs.length (by omega) _ xs h.2 rfl, contract_append _ _ _ _ h.1]
      congr 1
      apply contract_sublist_congr
      intro t ht he
      exact ih t.length (by omega) P t (fun z hz => h.2 z (ht.subset hz)) rfl

theorem partialWick_vanish (k : α → α → R) (P : List α → R) (xs : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, k x y = 0) : partialWick k P xs = P xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    rw [partialWick_cons, contract_vanish, add_zero, ih]
    · exact fun z hz y hy => h z (by simp [hz]) y (by simp [hy])
    · exact fun y hy => h x (by simp) y (by simp [hy])

/-- Expand only the internal contractions of a single cluster. -/
theorem wick_add_append (k l : α → α → R) (xs ys : List α) (h : ∀ x y, y ∈ ys → k x y = 0) :
    wick (fun x y => k x y + l x y) (xs ++ ys) = partialWick k (fun s => wick l (s ++ ys)) xs := by
  rw [wick_add, partialWick_append _ _ _ _ (fun x _ => h x)]
  simp_rw [partialWick_vanish k _ ys (fun x _ => h x)]

/-- The residual generator list always has the original parity. -/
theorem partialWick_congr (k : α → α → R) {P Q : List α → R} (xs : List α)
    (h : ∀ ys : List α, ys.Sublist xs → ys.length % 2 = xs.length % 2 → P ys = Q ys) :
    partialWick k P xs = partialWick k Q xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P Q with
  | ind n ih =>
    cases xs with
    | nil => exact h [] (by simp) rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [partialWick_cons, partialWick_cons]
      congr 1
      · apply ih xs.length (by omega) xs _ rfl
        intro ys hy he
        exact h _ (hy.cons_cons x) (by simp only [List.length_cons]; omega)
      · apply contract_sublist_congr
        intro ys hy he
        apply ih ys.length (by omega) ys _ rfl
        intro zs hz ht
        exact h zs ((hz.trans hy).cons x) (by simp only [List.length_cons]; omega)

end Unification.OmegaNetworks.Sphere
end

section
namespace Unification.OmegaNetworks.Sphere

variable {α β ι R : Type*} [CommRing R]

private theorem contract_map (f : α → β) (q : β → R) (P : List β → R) (xs : List α) :
    contract q P (xs.map f) =
      contract (fun x => q (f x)) (fun ys => P (ys.map f)) xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, contract_cons, contract_cons, ih]
    rfl

theorem wick_map (k : β → β → R) (f : α → β) (xs : List α) :
    wick k (xs.map f) = wick (fun x y => k (f x) (f y)) xs := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.map_cons, wick_cons, wick_cons, contract_map]
      apply contract_congr
      intro ys hy
      exact ih ys.length (by simp only [List.length_cons] at h; omega) ys rfl

private theorem contract_linear (s : Finset ι) (c : ι → R) (g : ι → α → R)
    (P : List α → R) (xs : List α) :
    contract (fun x => ∑ i ∈ s, c i * g i x) P xs =
      ∑ i ∈ s, c i * contract (g i) P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    simp only [contract_cons, ih, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]

/-- Linearity in one row and its corresponding column. -/
theorem wick_linear {k : α → α → R} (skew : ∀ x y, k y x = -k x y)
    {x : α} {s : Finset ι} {c : ι → R} {g : ι → α}
    (hx : ∀ y, k x y = ∑ i ∈ s, c i * k (g i) y) (p q : List α) :
    wick k (p ++ x :: q) = ∑ i ∈ s, c i * wick k (p ++ g i :: q) := by
  have front (y : α) : wick k (p ++ y :: q) =
      (-1 : R) ^ p.length * wick k (y :: (p ++ q)) := by
    simpa using wick_swap_blocks skew [] p [y] q
  simp only [front, wick_cons]
  rw [funext hx, contract_linear, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

end Unification.OmegaNetworks.Sphere
end

section
/-! Additive degrees of perfect pairing monomials. -/

namespace Unification.OmegaNetworks.Sphere

variable {A R S : Type*} [CommRing R] [CommRing S] {r : ℕ}

abbrev weight (xs : List (A × Mode r)) := energy (xs.map Prod.snd)

theorem weight_cons (x : A × Mode r) (xs : List (A × Mode r)) :
    weight (x :: xs) = 2 * x.2.2 + 1 + weight xs := rfl

private theorem wick_graded (D : ℕ → R → S → Prop)
    (h₀ : ∀ n, D n 0 0) (h₁ : D 0 1 1)
    (hsub : ∀ {n x y z w}, D n x y → D n z w → D n (x - z) (y - w))
    (hmul : ∀ {n m x y z w}, D n x y → D m z w → D (n + m) (x * z) (y * w))
    (k : A × Mode r → A × Mode r → R) (l : A × Mode r → A × Mode r → S)
    (h : ∀ x y, D (x.2.2 + y.2.2 + 1) (k x y) (l x y)) (xs : List (A × Mode r)) :
    D (weight xs / 2) (wick k xs) (wick l xs) := by
  have recu (x : A × Mode r) (ys : List (A × Mode r)) (d : ℕ)
      (P : List (A × Mode r) → R) (Q : List (A × Mode r) → S)
      (hp : ∀ zs : List (A × Mode r), zs.length + 1 = ys.length →
        D ((d + weight zs) / 2) (P zs) (Q zs)) :
      D ((d + weight (x :: ys)) / 2) (contract (k x) P ys) (contract (l x) Q ys) := by
    induction ys generalizing d P Q with
    | nil => exact h₀ _
    | cons y ys ih =>
      rw [contract_cons, contract_cons]
      apply hsub
      · rw [show (d + weight (x :: y :: ys)) / 2 =
          x.2.2 + y.2.2 + 1 + (d + weight ys) / 2 by rw [weight_cons, weight_cons]; omega]
        exact hmul (h x y) (hp ys rfl)
      · rw [show d + weight (x :: y :: ys) = d + (2 * y.2.2 + 1) + weight (x :: ys) by
          simp only [weight_cons]; omega]
        refine ih _ _ _ fun zs hz => ?_
        simpa only [weight_cons, add_assoc] using hp (y :: zs) (by simp [hz])
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simpa [weight, energy] using h₁
    | cons x xs =>
      rw [wick_cons, wick_cons, ← zero_add (weight (x :: xs))]
      refine recu _ _ _ _ _ fun ys hy => ?_
      rw [zero_add]
      exact ih ys.length (by simp only [List.length_cons] at hn; omega) ys rfl

theorem wick_scale_energy (k : A × Mode r → A × Mode r → R) (c : R) (xs : List (A × Mode r)) :
    wick (fun x y => c ^ (x.2.2 + y.2.2 + 1) * k x y) xs =
      c ^ (weight xs / 2) * wick k xs := by
  refine wick_graded (fun n a b => a = c ^ n * b) (by simp) (by simp) ?_ ?_ _ k
    (fun _ _ => rfl) xs
  · rintro n _ _ _ _ rfl rfl
    rw [mul_sub]
  · rintro n m _ _ _ _ rfl rfl
    rw [pow_add, mul_mul_mul_comm]

open Polynomial

/-- Two charts of a homogeneous binary form of degree `n`. -/
def BinaryForm (n : ℕ) (p q : R[X]) : Prop := p.natDegree ≤ n ∧ p.reflect n = q

theorem BinaryForm.zero (n : ℕ) : BinaryForm n (0 : R[X]) 0 := by
  simp [BinaryForm]

theorem BinaryForm.const (a : R) : BinaryForm 0 (C a) (C a) := by
  simp [BinaryForm, reflect_C]

theorem BinaryForm.mul {n m : ℕ} {a b p q : R[X]} (h : BinaryForm n a b)
    (h' : BinaryForm m p q) : BinaryForm (n + m) (a * p) (b * q) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1),
    by rw [reflect_mul a p h.1 h'.1, h.2, h'.2]⟩

theorem BinaryForm.pow {n : ℕ} {a b : R[X]} (h : BinaryForm n a b) (k : ℕ) :
    BinaryForm (n * k) (a ^ k) (b ^ k) := by
  induction k with
  | zero => simpa using BinaryForm.const (1 : R)
  | succ k ih => simpa [mul_add, pow_succ] using ih.mul h

theorem wick_form (k l : A × Mode r → A × Mode r → R[X]) (m : ℕ)
    (h : ∀ x y, BinaryForm (m * (x.2.2 + y.2.2 + 1)) (k x y) (l x y)) (xs : List (A × Mode r)) :
    BinaryForm (m * (weight xs / 2)) (wick k xs) (wick l xs) := by
  refine wick_graded (fun n => BinaryForm (m * n)) (fun _ => BinaryForm.zero _)
    (by simpa using BinaryForm.const (1 : R)) ?_ ?_ k l h xs
  · intro n x y z w h₁ h₂
    exact ⟨(natDegree_sub_le x z).trans (max_le h₁.1 h₂.1),
      by rw [reflect_sub, h₁.2, h₂.2]⟩
  · intro n p x y z w h₁ h₂
    rw [mul_add]
    exact h₁.mul h₂

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Ordered wedge coordinates

Adjacent swaps contribute minus signs. Vanishing on repeated generators is a
separate condition so normalization is valid also in characteristic two.
-/

namespace Unification.OmegaNetworks.Sphere

def Wedge (r : ℕ) := {x : List (Mode r) // x.Pairwise (fun a b => toLex a < toLex b)}

variable {R : Type*} [CommRing R] {r : ℕ}

/-- Every mode contributes an odd amount of doubled energy. -/
theorem energy_mod_two (x : List (Mode r)) : energy x % 2 = x.length % 2 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    change (2 * a.2 + 1 + energy x) % 2 = (x.length + 1) % 2
    omega

theorem Wedge.nodup (w : Wedge r) : w.val.Nodup :=
  w.property.imp (fun h h' => (ne_of_lt h) (congrArg toLex h'))

def Alternates (φ : List (Mode r) → R) : Prop :=
  (∀ p x y s, φ (p ++ x :: y :: s) = -φ (p ++ y :: x :: s)) ∧
  (∀ p q s x, φ (p ++ x :: (q ++ x :: s)) = 0)

private theorem Alternates.repeat {φ : List (Mode r) → R} (h : Alternates φ)
    (x : List (Mode r)) (hx : ¬x.Nodup) (p : List (Mode r)) : φ (p ++ x) = 0 := by
  induction x generalizing p with
  | nil => exact (hx List.nodup_nil).elim
  | cons a x ih =>
    by_cases ha : a ∈ x
    · obtain ⟨q, s, rfl⟩ := List.append_of_mem ha
      exact h.2 p q s a
    · simpa using ih (fun ht => hx (ht.cons ha)) (p ++ [a])

private theorem perm_sign {x y : List (Mode r)} (h : x.Perm y) :
    ∃ c : R, ∀ φ : List (Mode r) → R, Alternates φ → ∀ p, φ (p ++ x) = c * φ (p ++ y) := by
  induction h with
  | nil => exact ⟨1, fun _ _ _ => (one_mul _).symm⟩
  | cons a _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, fun φ hφ p => by simpa using hc φ hφ (p ++ [a])⟩
  | swap a b s =>
    exact ⟨-1, fun φ hφ p => by rw [neg_one_mul, hφ.1 p b a s]⟩
  | trans _ _ ih ij =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := ij
    exact ⟨c * d, fun φ hφ p => by rw [hc φ hφ, hd φ hφ, mul_assoc]⟩

/-- The same ordered basis coordinates work for every alternating evaluation. -/
theorem normalize (R : Type*) [CommRing R] {r : ℕ} (x : List (Mode r)) :
    ∃ A : Wedge r →₀ R, (∀ y ∈ A.support, x.Perm y.val) ∧
      ∀ φ : List (Mode r) → R, Alternates φ →
        φ x = Finsupp.linearCombination R (fun y : Wedge r => φ y.val) A := by
  classical
  by_cases hx : x.Nodup
  · let rel (a b : Mode r) := toLex a ≤ toLex b
    have : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
    have : IsTrans _ rel := ⟨fun _ _ _ => le_trans⟩
    have hp := (List.perm_insertionSort rel x).symm
    let w : Wedge r := ⟨_, ((List.pairwise_insertionSort rel x).and (hp.nodup_iff.mp hx)).imp
      (fun h => lt_of_le_of_ne h.1 (toLex.injective.ne h.2))⟩
    obtain ⟨c, hc⟩ := perm_sign (R := R) hp
    refine ⟨Finsupp.single w c, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hy)]
      exact hp
    · intro φ hφ
      rw [Finsupp.linearCombination_single, smul_eq_mul]
      exact hc φ hφ []
  · refine ⟨0, by simp, ?_⟩
    intro φ hφ
    rw [map_zero]
    exact hφ.repeat x hx []

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Factoring a signed pairing sum through an ordered wedge basis

After contracting a partial matching inside a cluster, each remaining
row is a finite linear combination of the center rows. The coefficients
of the resulting ordered wedges are uniform in the exterior list.
-/

namespace Unification.OmegaNetworks.Sphere

variable {R α ι : Type*} [CommRing R] {r : ℕ}

private theorem contract_mem (M : Submodule R (ι → R)) (f : α → R) (P : ι → List α → R)
    (xs : List α) (h : ∀ ys : List α, ys.Sublist xs → ys.length + 1 = xs.length →
      (fun i => P i ys) ∈ M) :
    (fun i => contract f (P i) xs) ∈ M := by
  induction xs generalizing P with
  | nil => exact M.zero_mem
  | cons x xs ih =>
    have hc := ih (fun i s => P i (x :: s))
      (fun ys hy he => h (x :: ys) (hy.cons_cons x) (by simp [he]))
    exact M.sub_mem (M.smul_mem (f x) (h xs (by simp) rfl)) hc

theorem partial_mem (M : Submodule R (ι → R)) (k : α → α → R) (P : ι → List α → R)
    (xs : List α) (h : ∀ ys : List α, ys.Sublist xs → (fun i => P i ys) ∈ M) :
    (fun i => partialWick k (P i) xs) ∈ M := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => exact h [] (by simp)
    | cons x xs =>
      simp only [List.length_cons] at hn
      have hu := ih xs.length (by omega) (fun i s => P i (x :: s)) xs
        (fun ys hy => h (x :: ys) (hy.cons_cons x)) rfl
      have hc := contract_mem M (k x) (fun i => partialWick k (P i)) xs
        (fun ys hy he => ih ys.length (by omega) P ys
          (fun zs hz => h zs ((hz.trans hy).cons x)) rfl)
      simp only [partialWick_cons]
      exact M.add_mem hu hc

variable {l : α → α → R}

theorem alternates_map (skew : ∀ x y, l y x = -l x y) (diag : ∀ x, l x x = 0)
    (c : Mode r → α) (ys : List α) :
    Alternates (fun xs => wick l (xs.map c ++ ys)) := by
  constructor
  · intro p x y s
    simpa using wick_swap skew (p.map c) (s.map c ++ ys) (c y) (c x)
  · intro p q s x
    simpa using wick_repeat skew diag (p.map c) (q.map c) (s.map c ++ ys) (c x)

/-- A cluster in a kernel with an internal and a residual part factors
through finitely many basis wedges. Each spectator list may be chosen
after the coefficients have been fixed. -/
theorem wick_factor (k : α → α → R) (skew : ∀ x y, l y x = -l x y)
    (diag : ∀ x, l x x = 0) (c : Mode r → α) (xs : List α)
    (rows : ∀ x ∈ xs, ∃ (s : Finset ℕ) (q : ℕ → R) (g : ℕ → Mode r),
      ∀ y, l x y = ∑ i ∈ s, q i * l (c (g i)) y) :
    ∃ v : Wedge r →₀ R, ∀ ys : List α, (∀ x y, y ∈ ys → k x y = 0) →
      wick (fun x y => k x y + l x y) (xs ++ ys) =
        ∑ z ∈ v.support, v z * wick l (z.val.map c ++ ys) := by
  classical
  let W (u : Wedge r) (ys : List α) := wick l (u.val.map c ++ ys)
  let M := (Finsupp.linearCombination R W).range
  have residual (s : List α) (hs : s ⊆ xs) (p : List (Mode r)) :
      (fun ys => wick l (p.map c ++ s ++ ys)) ∈ M := by
    induction s generalizing p with
    | nil =>
      obtain ⟨v, _, hv⟩ := normalize R p
      refine ⟨v, funext fun ys => ?_⟩
      simpa [W, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
        using (hv _ (alternates_map skew diag c ys)).symm
    | cons x s ih =>
      obtain ⟨t, q, g, he⟩ := rows x (hs (by simp))
      have hs' : s ⊆ xs := fun y hy => hs (by simp [hy])
      have hv := M.sum_mem (fun i (_ : i ∈ t) => M.smul_mem (q i) (ih hs' (p ++ [g i])))
      convert hv using 1
      funext ys
      simpa [Finset.sum_apply] using wick_linear skew he (p.map c) (s ++ ys)
  obtain ⟨v, hv⟩ := partial_mem M k (fun ys s => wick l (s ++ ys)) xs
    (fun s hs => residual s hs.subset [])
  refine ⟨v, fun ys h => ?_⟩
  rw [wick_add_append k l xs ys h]
  simpa [W, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using
    (congrFun hv ys).symm

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Changing generators in a wedge

The expansion in the ordered basis is independent of all spectator
insertions. It preserves length and respects additive energy bounds.
-/

namespace Unification.OmegaNetworks.Sphere

variable {R α β : Type*} [CommRing R] {r : ℕ} {k : α → α → R}

theorem wick_alternates (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    (label : Mode r → α) (a b : List α) :
    Alternates (fun xs => wick k (a ++ xs.map label ++ b)) := by
  constructor
  · intro p x y s
    simpa using wick_swap skew (a ++ p.map label) (s.map label ++ b) (label y) (label x)
  · intro p q s x
    simpa using wick_repeat skew diag (a ++ p.map label) (q.map label) (s.map label ++ b) (label x)

theorem substitute_modes (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    (source : β → α) (target : Mode r → α) (bound : β → ℕ)
    (rows : ∀ x, ∃ (s : Finset ℕ) (q : ℕ → R) (g : ℕ → Mode r),
      (∀ i ∈ s, 2 * (g i).2 + 1 ≤ bound x) ∧
      ∀ y, k (source x) y = ∑ i ∈ s, q i * k (target (g i)) y)
    (xs : List β) (p : List (Mode r)) :
    ∃ v : Wedge r →₀ R,
      (∀ y ∈ v.support, energy y.val ≤ energy p + (xs.map bound).sum ∧
        y.val.length = p.length + xs.length) ∧
      ∀ a b : List α, wick k (a ++ p.map target ++ xs.map source ++ b) =
        Finsupp.linearCombination R (fun y : Wedge r => wick k (a ++ y.val.map target ++ b)) v := by
  classical
  induction xs generalizing p with
  | nil =>
    obtain ⟨v, hv, he⟩ := normalize R p
    refine ⟨v, ?_, fun a b => ?_⟩
    · intro y hy
      have h := (hv y hy).symm
      exact ⟨(h.map (fun i => 2 * i.2 + 1)).sum_eq.le, h.length_eq⟩
    · simpa using he _ (wick_alternates skew diag target a b)
  | cons x xs ih =>
    obtain ⟨s, q, g, hb, hrow⟩ := rows x
    choose v hv he using fun i => ih (p ++ [g i])
    refine ⟨∑ i ∈ s, q i • v i, ?_, ?_⟩
    · intro y hy
      rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hy
      obtain ⟨i, hi, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      have hiy : y ∈ (v i).support := by
        rw [Finsupp.mem_support_iff]
        intro hy'
        simp [hy'] at hy
      obtain ⟨h₁, h₂⟩ := hv i y hiy
      have := hb i hi
      simp only [energy, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil] at h₁ h₂ ⊢
      omega
    · intro a b
      have hl := wick_linear skew hrow (a ++ p.map target) (xs.map source ++ b)
      simp only [map_sum, map_smul, smul_eq_mul, ← he]
      simpa using hl

end Unification.OmegaNetworks.Sphere
end

/-! # Preparing a coefficient tensor at one auxiliary site -/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Tensor

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

private theorem place_single (U : Tensor F A) (s : A ⊕ Unit) :
    place (fun _ => s) U ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_bound U
  have bound := place_mono (fun _ : A => s) (hn.trans (natCast_le (Nat.le_succ n)))
  have hs : Finset.univ.image (fun _ : A => s) = {s, s} := by
    ext t
    simp [eq_comm]
  rw [← shared_all F (n + 1), place_shared, hs, ← wire, wire_self F s (Nat.succ_pos n)] at bound
  exact bound

variable {g : Tensor F (A ⊕ Unit) →+* ℝ}

theorem preparation (hg : Monotone g) (U : Raw F A) :
    Real.log (g (pad Unit (ofRaw U))) ≤
      ∑ i, dist g (.inl i) (.inr ()) * Real.log (Fintype.card (U.leg i)) := by
  by_cases h : ofRaw U = 0
  · rw [h, (padding Unit).zero, map_zero, Real.log_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (dist_nonneg g hg _ _) (by positivity)
  let p : A → A ⊕ Unit := fun _ => .inr ()
  have h0 := hg (place_single (ofRaw U) (.inr ()))
  have hcost : Real.log (g (place p (ofRaw U))) ≤ 0 :=
    Real.log_nonpos (price_place_pos g hg p h).le (by simpa using h0)
  have hs := (abs_sub_le_iff.mp (price_transport g hg U h Sum.inl p)).1
  rw [place_inl] at hs
  exact (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hcost)).trans hs

/-- Sending all legs of a common binary label costs at least one bit. -/
theorem preparation_lower (hg : Monotone g) {f : Tensor F A →+* ℝ}
    (he : ∀ T, g (pad Unit T) = f T) :
    1 ≤ ∑ i, dist g (.inl i) (.inr ()) := by
  have h := preparation hg (Raw.diag F A (Fin 2))
  rw [he, diag_fin, map_natCast] at h
  change Real.log (2 : ℕ) ≤ ∑ i, dist g (.inl i) (.inr ()) * Real.log (Fintype.card (Fin 2)) at h
  rw [Fintype.card_fin, ← Finset.sum_mul] at h
  exact (le_mul_iff_one_le_left (Real.log_pos (by norm_num))).mp h

end Unification.OmegaNetworks.Spectral.Tensor
end
