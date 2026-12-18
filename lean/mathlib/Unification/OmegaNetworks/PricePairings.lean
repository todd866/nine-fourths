-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceWires
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

section
/-!
# Translation of a contraction at a nilpotent parameter

The negative binomial expansion truncates because the parameter is nilpotent.
All coefficients are integral and the proof uses no division.
-/

namespace Unification.OmegaNetworks.Compression.Sphere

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

end Unification.OmegaNetworks.Compression.Sphere
end

section

namespace Unification.OmegaNetworks.Compression.Sphere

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

end Unification.OmegaNetworks.Compression.Sphere
end

section
/-!
# The three-point fermion kernel

The points are zero, one and infinity. The infinity pairing uses the
ordinary dual basis, with no factor of a square root of minus one.
`dual` denotes a triangular change of modes at the middle point.
-/

namespace Unification.OmegaNetworks.Compression.Sphere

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

end Unification.OmegaNetworks.Compression.Sphere
end

section
/-!
# The sphere kernel and motion of one site

A mode contraction is polynomial in the reciprocal separation. For a
nilpotent displacement `u²`, the translated separation can be inverted
exactly by a finite geometric sum.
-/

namespace Unification.OmegaNetworks.Compression.Sphere

open Finset

variable {R : Type*} [CommRing R] {F : Type*} [Field F] {r : ℕ}

def coeff (x y : Mode r) (z : R) : R :=
  if x.1 = y.1 then (-1) ^ y.2 * (x.2 + y.2).choose y.2 * z ^ (x.2 + y.2 + 1) else 0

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

end Unification.OmegaNetworks.Compression.Sphere
end

section
/-!
# Fermionic pairing sums

The recursion pairs the first generator with one of the remaining ones.
Moving the partner left by one position changes its sign. Cancellation
of repeated generators uses a square-zero contraction, even in characteristic two.
-/

namespace Unification.OmegaNetworks.Compression.Sphere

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

private def pairSumAux (k : α → α → R) : ℕ → List α → R
  | _, [] => 1
  | 0, _ :: _ => 0
  | n + 1, x :: xs => contract (k x) (pairSumAux k n) xs

/-- The signed perfect matching sum in list order. -/
def pairSum (k : α → α → R) (xs : List α) : R := pairSumAux k xs.length xs

private theorem pairSumAux_eq (k : α → α → R) (n : ℕ) (xs : List α) (hn : xs.length ≤ n) :
    pairSumAux k n xs = pairSum k xs := by
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp [pairSumAux, pairSum]
    | cons x xs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [pairSum, List.length_cons, pairSumAux]
        apply contract_congr
        intro ys hy
        simp only [List.length_cons] at hn
        rw [ih n (by omega) ys (by omega), ih xs.length (by omega) ys (by omega)]

@[simp] theorem pairSum_nil (k : α → α → R) : pairSum k [] = 1 := rfl

theorem pairSum_cons (k : α → α → R) (x : α) (xs : List α) :
    pairSum k (x :: xs) = contract (k x) (pairSum k) xs := by
  change contract (k x) (pairSumAux k xs.length) xs = _
  exact contract_congr _ _ fun ys hy => pairSumAux_eq k _ ys (by omega)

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

theorem pairSum_odd {xs : List α} (h : xs.length % 2 = 1) : pairSum k xs = 0 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [pairSum_cons, ← contract_zero (k x) xs]
      apply contract_congr
      intro ys hy
      simp only [List.length_cons] at h hn
      exact ih ys.length (by omega) (by omega) rfl

private theorem pairSum_two (x y : α) (xs : List α) :
    pairSum k (x :: y :: xs) =
      k x y * pairSum k xs - contract (k x) (contract (k y) (pairSum k)) xs := by
  rw [pairSum_cons, contract_cons, show (fun ys => pairSum k (y :: ys)) = _ from funext (pairSum_cons k y)]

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

theorem pairSum_swap (skew : ∀ x y, k y x = -k x y) (p s : List α) (x y : α) :
    pairSum k (p ++ y :: x :: s) = -pairSum k (p ++ x :: y :: s) := by
  induction hn : p.length using Nat.strong_induction_on generalizing p s with
  | ind n ih =>
    cases p with
    | nil =>
      simp only [List.nil_append, pairSum_two]
      rw [skew x y, contract_anticomm]
      ring
    | cons z p =>
      simp only [List.cons_append, pairSum_cons]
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

private theorem pairSum_adjacent_repeat (diag : ∀ x, k x x = 0) (p s : List α) (x : α) :
    pairSum k (p ++ x :: x :: s) = 0 := by
  induction hn : p.length using Nat.strong_induction_on generalizing p s with
  | ind n ih =>
    cases p with
    | nil => simp only [List.nil_append, pairSum_two, diag, zero_mul, contract_square, sub_self]
    | cons z p =>
      simp only [List.cons_append, pairSum_cons]
      apply contract_repeat
      intro q hq t
      exact ih q.length (by simp only [List.length_cons] at hn; omega) q t rfl

private theorem pairSum_move (skew : ∀ x y, k y x = -k x y) (p q s : List α) (x : α) :
    pairSum k (p ++ x :: (q ++ s)) = (-1 : R) ^ q.length * pairSum k (p ++ (q ++ x :: s)) := by
  induction q generalizing p with
  | nil => simp
  | cons y q ih =>
    have e := ih (p ++ [y])
    simp only [List.append_assoc, List.singleton_append] at e
    rw [List.cons_append, pairSum_swap skew, e, List.length_cons, pow_succ, List.cons_append]
    ring

theorem pairSum_repeat (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    (p q s : List α) (x : α) :
    pairSum k (p ++ x :: (q ++ x :: s)) = 0 := by
  rw [pairSum_move skew, ← List.append_assoc, pairSum_adjacent_repeat diag, mul_zero]

theorem pairSum_swap_blocks (skew : ∀ x y, k y x = -k x y) (p a b s : List α) :
    pairSum k (p ++ a ++ b ++ s) =
      (-1 : R) ^ (a.length * b.length) * pairSum k (p ++ b ++ a ++ s) := by
  induction a generalizing p with
  | nil => simp
  | cons x a ih =>
    have e := ih (p ++ [x])
    simp only [List.append_assoc, List.singleton_append] at e
    simp only [List.cons_append] at e
    simp only [List.append_assoc, List.cons_append, List.length_cons, Nat.add_mul, one_mul, pow_add]
    rw [e, pairSum_move skew, mul_assoc]

/-- Reversing a list exchanges its first and last element, then its second
and penultimate element, and so on. -/
theorem pairSum_reverse_sign (skew : ∀ x y, k y x = -k x y) (p xs s : List α) :
    pairSum k (p ++ xs.reverse ++ s) = (-1 : R) ^ (xs.length / 2) * pairSum k (p ++ xs ++ s) := by
  match xs with
  | [] => simp
  | [_] => simp
  | x :: y :: zs =>
    have e := pairSum_swap_blocks skew p zs.reverse [y, x] s
    have t := pairSum_reverse_sign skew (p ++ [y, x]) zs s
    have signo : (-1 : R) ^ (zs.reverse.length * [y, x].length) = 1 := by
      change (-1 : R) ^ (zs.reverse.length * 2) = _
      rw [Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [signo, one_mul, t] at e
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, show (zs.length + 1 + 1) / 2 = zs.length / 2 + 1 by omega, pow_succ]
    rw [e, pairSum_swap skew]
    ring

private theorem contract_scale_left (f : α → R) (P : List α → R) (c : R) (xs : List α) :
    contract (fun y => c * f y) P xs = c * contract f P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_cons, contract_cons, ih]; ring

theorem pairSum_scale_kernel (k : α → α → R) (c : R) (xs : List α) :
    pairSum (fun x y => c * k x y) xs = c ^ (xs.length / 2) * pairSum k xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    match xs with
    | [] => subst n; simp
    | [x] => simp [pairSum_cons]
    | x :: y :: zs =>
      simp only [List.length_cons] at hn
      rw [pairSum_cons, pairSum_cons, contract_scale_left]
      have e : contract (k x) (pairSum (fun x y => c * k x y)) (y :: zs) =
          contract (k x) (fun us => c ^ (zs.length / 2) * pairSum k us) (y :: zs) := by
        apply contract_congr
        intro us hu
        simp only [List.length_cons] at hu
        exact ih zs.length (by omega) us (by omega)
      rw [e, contract_scale, show n / 2 = zs.length / 2 + 1 by omega, pow_succ', mul_assoc]

theorem pairSum_reverse (skew : ∀ x y, k y x = -k x y) (xs : List α) :
    pairSum k xs.reverse = pairSum (fun x y => -k x y) xs := by
  simpa using (pairSum_reverse_sign skew [] xs []).trans (by
    simpa using (pairSum_scale_kernel k (-1) xs).symm)

end Unification.OmegaNetworks.Compression.Sphere
end

section
/-!
# Splitting a pairing sum

A partial matching contracts some pairs and applies a residual weight to
the unmatched generators in their original order. The decomposition only
uses commutative ring operations.
-/

namespace Unification.OmegaNetworks.Compression.Sphere

variable {α R : Type*} [CommRing R]

private def partialAux (k : α → α → R) : ℕ → (List α → R) → List α → R
  | 0, P, xs => P xs
  | _ + 1, P, [] => P []
  | n + 1, P, x :: xs => partialAux k n (fun ys => P (x :: ys)) xs +
      contract (k x) (partialAux k n P) xs

/-- Signed sum over partial matchings, weighted by the residual list. -/
def partialPairSum (k : α → α → R) (P : List α → R) (xs : List α) : R :=
  partialAux k xs.length P xs

private theorem partialAux_eq (k : α → α → R) (P : List α → R)
    (n : ℕ) (xs : List α) (hn : xs.length ≤ n) :
    partialAux k n P xs = partialPairSum k P xs := by
  induction n using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => cases n <;> rfl
    | cons x xs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [List.length_cons] at hn
        simp only [partialPairSum, List.length_cons, partialAux]
        rw [ih n (by omega) _ xs (by omega)]
        congr 1
        apply contract_congr
        intro ys hy
        rw [ih n (by omega) P ys (by omega), ih xs.length (by omega) P ys (by omega)]

@[simp] theorem partialPairSum_nil (k : α → α → R) (P : List α → R) :
    partialPairSum k P [] = P [] := rfl

theorem partialPairSum_cons (k : α → α → R) (P : List α → R) (x : α) (xs : List α) :
    partialPairSum k P (x :: xs) = partialPairSum k (fun ys => P (x :: ys)) xs +
      contract (k x) (partialPairSum k P) xs := by
  change partialPairSum k _ xs + contract (k x) (partialAux k xs.length P) xs = _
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

theorem partialPairSum_linear (k : α → α → R) (P Q : List α → R) (c : R) (xs : List α) :
    partialPairSum k (fun t => c * P t - Q t) xs =
      c * partialPairSum k P xs - partialPairSum k Q xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P Q with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e := ih xs.length (by omega) (fun t => P (x :: t)) (fun t => Q (x :: t)) xs rfl
      have h : contract (k x) (partialPairSum k (fun t => c * P t - Q t)) xs =
          contract (k x) (fun t => c * partialPairSum k P t - partialPairSum k Q t) xs :=
        contract_congr _ _ fun t ht => ih t.length (by omega) P Q t rfl
      simp only [partialPairSum_cons, e, h, contract_sub, contract_scale]
      ring

/-- Deletion commutes with the partial matching sum because each contracted
pair crosses an unmatched generator with sign one. -/
theorem partialPairSum_contract (k : α → α → R) (f : α → R) (P : List α → R) (xs : List α) :
    partialPairSum k (contract f P) xs = contract f (partialPairSum k P) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e := ih xs.length (by omega) (fun t => P (x :: t)) xs rfl
      have h : contract (k x) (partialPairSum k (contract f P)) xs =
          contract (k x) (contract f (partialPairSum k P)) xs :=
        contract_congr _ _ fun t ht => ih t.length (by omega) P t rfl
      simp only [partialPairSum_cons, contract_cons, partialPairSum_linear, e, h, contract_add]
      rw [contract_anticomm]
      ring

/-- Choose which pairs use the first kernel. All other pairs use the second. -/
theorem pairSum_add (k l : α → α → R) (xs : List α) :
    pairSum (fun x y => k x y + l x y) xs = partialPairSum k (pairSum l) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e (f : α → R) : contract f (pairSum (fun x y => k x y + l x y)) xs =
          contract f (partialPairSum k (pairSum l)) xs :=
        contract_congr _ _ fun t ht => ih t.length (by omega) t rfl
      rw [pairSum_cons, partialPairSum_cons, contract_add_left, e, e,
        show (fun t => pairSum l (x :: t)) = _ from funext (pairSum_cons l x), partialPairSum_contract,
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
theorem partialPairSum_append (k : α → α → R) (P : List α → R) (xs ys : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, k x y = 0) :
    partialPairSum k P (xs ++ ys) =
      partialPairSum k (fun s => partialPairSum k (fun t => P (s ++ t)) ys) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      simp only [List.forall_mem_cons] at h
      rw [List.cons_append, partialPairSum_cons, partialPairSum_cons,
        ih xs.length (by omega) _ xs h.2 rfl, contract_append _ _ _ _ h.1]
      congr 1
      apply contract_sublist_congr
      intro t ht he
      exact ih t.length (by omega) P t (fun z hz => h.2 z (ht.subset hz)) rfl

theorem partialPairSum_vanish (k : α → α → R) (P : List α → R) (xs : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, k x y = 0) : partialPairSum k P xs = P xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    rw [partialPairSum_cons, contract_vanish, add_zero, ih]
    · exact fun z hz y hy => h z (by simp [hz]) y (by simp [hy])
    · exact fun y hy => h x (by simp) y (by simp [hy])

/-- Expand only the internal contractions of a single cluster. -/
theorem pairSum_add_append (k l : α → α → R) (xs ys : List α) (h : ∀ x y, y ∈ ys → k x y = 0) :
    pairSum (fun x y => k x y + l x y) (xs ++ ys) = partialPairSum k (fun s => pairSum l (s ++ ys)) xs := by
  rw [pairSum_add, partialPairSum_append _ _ _ _ (fun x _ => h x)]
  simp_rw [partialPairSum_vanish k _ ys (fun x _ => h x)]

end Unification.OmegaNetworks.Compression.Sphere
end

section
namespace Unification.OmegaNetworks.Compression.Sphere

variable {α β ι R : Type*} [CommRing R]

private theorem contract_map (f : α → β) (q : β → R) (P : List β → R) (xs : List α) :
    contract q P (xs.map f) =
      contract (fun x => q (f x)) (fun ys => P (ys.map f)) xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, contract_cons, contract_cons, ih]
    rfl

theorem pairSum_map (k : β → β → R) (f : α → β) (xs : List α) :
    pairSum k (xs.map f) = pairSum (fun x y => k (f x) (f y)) xs := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.map_cons, pairSum_cons, pairSum_cons, contract_map]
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
theorem pairSum_linear {k : α → α → R} (skew : ∀ x y, k y x = -k x y)
    {x : α} {s : Finset ι} {c : ι → R} {g : ι → α}
    (hx : ∀ y, k x y = ∑ i ∈ s, c i * k (g i) y) (p q : List α) :
    pairSum k (p ++ x :: q) = ∑ i ∈ s, c i * pairSum k (p ++ g i :: q) := by
  have front (y : α) : pairSum k (p ++ y :: q) =
      (-1 : R) ^ p.length * pairSum k (y :: (p ++ q)) := by
    simpa using pairSum_swap_blocks skew [] p [y] q
  simp only [front, pairSum_cons]
  rw [funext hx, contract_linear, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

end Unification.OmegaNetworks.Compression.Sphere
end

section
/-! Homogeneous binary forms in two charts. -/

namespace Unification.OmegaNetworks.Compression.Sphere

variable {R : Type*} [CommRing R]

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

end Unification.OmegaNetworks.Compression.Sphere
end

section
/-!
# Ordered wedge coordinates

Adjacent swaps contribute minus signs. Vanishing on repeated generators is a
separate condition so normalization is valid also in characteristic two.
-/

namespace Unification.OmegaNetworks.Compression.Sphere

def Wedge (r : ℕ) := {x : List (Mode r) // x.Pairwise (fun a b => toLex a < toLex b)}

variable {R : Type*} [CommRing R] {r : ℕ}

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

end Unification.OmegaNetworks.Compression.Sphere
end

section
/-!
# Factoring a pairing sum through an ordered wedge basis

After contracting a partial matching inside a cluster, each remaining
row is a finite linear combination of the center rows. The coefficients
of the resulting ordered wedges are uniform in the exterior list.
-/

namespace Unification.OmegaNetworks.Compression.Sphere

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
    (fun i => partialPairSum k (P i) xs) ∈ M := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => exact h [] (by simp)
    | cons x xs =>
      simp only [List.length_cons] at hn
      have hu := ih xs.length (by omega) (fun i s => P i (x :: s)) xs
        (fun ys hy => h (x :: ys) (hy.cons_cons x)) rfl
      have hc := contract_mem M (k x) (fun i => partialPairSum k (P i)) xs
        (fun ys hy he => ih ys.length (by omega) P ys
          (fun zs hz => h zs ((hz.trans hy).cons x)) rfl)
      simp only [partialPairSum_cons]
      exact M.add_mem hu hc

variable {l : α → α → R}

theorem alternates_map (skew : ∀ x y, l y x = -l x y) (diag : ∀ x, l x x = 0)
    (c : Mode r → α) (ys : List α) :
    Alternates (fun xs => pairSum l (xs.map c ++ ys)) := by
  constructor
  · intro p x y s
    simpa using pairSum_swap skew (p.map c) (s.map c ++ ys) (c y) (c x)
  · intro p q s x
    simpa using pairSum_repeat skew diag (p.map c) (q.map c) (s.map c ++ ys) (c x)

/-- A cluster in a kernel with an internal and a residual part factors
through finitely many basis wedges. Each spectator list may be chosen
after the coefficients have been fixed. -/
theorem pairSum_factor (k : α → α → R) (skew : ∀ x y, l y x = -l x y)
    (diag : ∀ x, l x x = 0) (c : Mode r → α) (xs : List α)
    (rows : ∀ x ∈ xs, ∃ (s : Finset ℕ) (q : ℕ → R) (g : ℕ → Mode r),
      ∀ y, l x y = ∑ i ∈ s, q i * l (c (g i)) y) :
    ∃ v : Wedge r →₀ R, ∀ ys : List α, (∀ x y, y ∈ ys → k x y = 0) →
      pairSum (fun x y => k x y + l x y) (xs ++ ys) =
        ∑ z ∈ v.support, v z * pairSum l (z.val.map c ++ ys) := by
  classical
  let W (u : Wedge r) (ys : List α) := pairSum l (u.val.map c ++ ys)
  let M := (Finsupp.linearCombination R W).range
  have residual (s : List α) (hs : s ⊆ xs) (p : List (Mode r)) :
      (fun ys => pairSum l (p.map c ++ s ++ ys)) ∈ M := by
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
      simpa [Finset.sum_apply] using pairSum_linear skew he (p.map c) (s ++ ys)
  obtain ⟨v, hv⟩ := partial_mem M k (fun ys s => pairSum l (s ++ ys)) xs
    (fun s hs => residual s hs.subset [])
  refine ⟨v, fun ys h => ?_⟩
  rw [pairSum_add_append k l xs ys h]
  simpa [W, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using
    (congrFun hv ys).symm

end Unification.OmegaNetworks.Compression.Sphere
end

section
/-!
# Changing generators in a wedge

The expansion in the ordered basis is independent of all spectator
insertions. It preserves length and respects additive energy bounds.
-/

namespace Unification.OmegaNetworks.Compression.Sphere

variable {R α β : Type*} [CommRing R] {r : ℕ} {k : α → α → R}

theorem pairSum_alternates (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    (label : Mode r → α) (a b : List α) :
    Alternates (fun xs => pairSum k (a ++ xs.map label ++ b)) := by
  constructor
  · intro p x y s
    simpa using pairSum_swap skew (a ++ p.map label) (s.map label ++ b) (label y) (label x)
  · intro p q s x
    simpa using pairSum_repeat skew diag (a ++ p.map label) (q.map label) (s.map label ++ b) (label x)

theorem substitute_modes (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    (source : β → α) (target : Mode r → α) (bound : β → ℕ)
    (rows : ∀ x, ∃ (s : Finset ℕ) (q : ℕ → R) (g : ℕ → Mode r),
      (∀ i ∈ s, 2 * (g i).2 + 1 ≤ bound x) ∧
      ∀ y, k (source x) y = ∑ i ∈ s, q i * k (target (g i)) y)
    (xs : List β) (p : List (Mode r)) :
    ∃ v : Wedge r →₀ R,
      (∀ y ∈ v.support, energy y.val ≤ energy p + (xs.map bound).sum ∧
        y.val.length = p.length + xs.length) ∧
      ∀ a b : List α, pairSum k (a ++ p.map target ++ xs.map source ++ b) =
        Finsupp.linearCombination R (fun y : Wedge r => pairSum k (a ++ y.val.map target ++ b)) v := by
  classical
  induction xs generalizing p with
  | nil =>
    obtain ⟨v, hv, he⟩ := normalize R p
    refine ⟨v, ?_, fun a b => ?_⟩
    · intro y hy
      have h := (hv y hy).symm
      exact ⟨(h.map (fun i => 2 * i.2 + 1)).sum_eq.le, h.length_eq⟩
    · simpa using he _ (pairSum_alternates skew diag target a b)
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
      have hl := pairSum_linear skew hrow (a ++ p.map target) (xs.map source ++ b)
      simp only [map_sum, map_smul, smul_eq_mul, ← he]
      simpa using hl

end Unification.OmegaNetworks.Compression.Sphere
end
