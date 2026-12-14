import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi

/-
Adapted from google-research/symmetric-q-stability-lean (Apache License 2.0), files
`QStab/Basic/Defs.lean` and `QStab/Fourier/Basic.lean`; modified for Lean v4.36 and this
library's conventions.

# Fourier analysis on a binary cube

A cube is the set of all ways to answer yes or no on a finite list of coordinates. A real
function on the cube expands in characters. Each character multiplies the `+1`/`-1` values of
a chosen subset of coordinates. Distinct characters are orthogonal under the uniform average,
and each has mean square one. For `|ρ| ≤ 1`, the noise operator averages over independent draws
of the coordinates, each agreeing with its original value with probability `(1 + ρ)/2`.

**THEOREM**. For every real `ρ`, the noise operator multiplies each character on `d` coordinates
by `ρ^d` (`T_chi`). For `d > 0`, this strictly damps the magnitude when `|ρ| < 1`, preserves it
when `|ρ| = 1` and amplifies it when `|ρ| > 1`. The operator preserves the average (`E_T`),
its kernel has total weight one (`kernel_sum_one`), and composition multiplies the parameters
(`T_T`). For `|ρ| ≤ 1`, it preserves the pointwise bound `|f x| ≤ 1` (`abs_T_le_one`).

Every function is the sum of its coefficients times their corresponding characters
(`fourier_expansion`). The average of a product is the sum of the products of the corresponding
coefficients (`plancherel`).

## REPORT

**THEOREM**. Ported from `QStab/Fourier/Basic.lean`: `E_add`, `E_smul`, `card_cube`,
`E_const`, `E_mono`, `E_lt_of_le_of_lt`, `E_sum`, `T_add`, `T_smul`, `sum_kfac`, `kfac_comm`,
`kernel_sum_one`, `T_const`, `E_T`, `abs_T_le_one`, the reflection lemmas `reflectMask_reflectMask`,
`sum_comp_reflectMask`, `E_comp_reflectMask`, `E_comp_not`, `T_comp_reflectMask`, `kfac_neg`,
`T_neg`, `kfac_xor`, the Walsh lemmas `chi_empty`, `chi_singleton`, `sgn_eq_or`,
`chi_eq_prod_univ`, `sum_chi_mul_chi`, `E_chi_mul_chi`, `fc_chi`, `kfac_eq`, `kernel_expand`,
`kernel_one`, `T_one`, `fourier_expansion`, `plancherel`, `T_chi`, `fc_T`, `fc_empty`,
`sum_fc_sq_of_isBoolean`, `sum_fc_sq_le_one_of_isBounded`, `T_injective`, and `T_T` from
`QStab/Fourier/HCAux.lean`. Definitions ported from `QStab/Basic/Defs.lean`: `sgn`, `E`, `kfac`,
`T`, `chi`, `fc`, `IsBoolean`, `IsBounded`, `reflectMask`.

Renames: none in statements. `Finset.abs_sum_le_sum_abs` now takes its summand and finset as
explicit arguments. `if_neg` is deprecated and appears as `ite_eq_right`. The kernel uses
`Bool.xor` by its full name. In `E_comp_not` a single `congr 1` now closes the goal, where the
source followed it with three further extensionality steps.

Not ported: the four statements identifying the cube definitions with the record on
`Fin N → Bool` (they live in `Unification.OneBitRecord`), and the definitions for sections,
compressions and the bulk function. Nothing is weakened. Theorems here are proved for every
finite index type with decidable equality, including the empty one.
-/

namespace Unification.CubeFourier

open Finset

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **DEFINITION**. The `±1` value of a Boolean coordinate: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- **DEFINITION**. Uniform expectation over the cube `ι → Bool`. -/
def E (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ Fintype.card ι

/-- **DEFINITION**. One factor of the noise kernel: `(1 + ρ)/2` if `a = b`, `(1 - ρ)/2`
otherwise. -/
def kfac (ρ : ℝ) (a b : Bool) : ℝ :=
  if a = b then (1 + ρ) / 2 else (1 - ρ) / 2

/-- **DEFINITION**. The noise operator `T_ρ f (x) = Σ_y ∏_i kfac ρ (x i) (y i) · f y`. -/
def T (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ y, (∏ i, kfac ρ (x i) (y i)) * f y

/-- **DEFINITION**. The Walsh character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
def chi (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

/-- **DEFINITION**. The Fourier coefficient `f̂(S) = E[f χ_S]`. -/
def fc (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  E (fun x => f x * chi S x)

/-- **DEFINITION**. `f` is Boolean (`±1`-valued). -/
def IsBoolean (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- **DEFINITION**. `f` takes values in `[-1, 1]`. -/
def IsBounded (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1

/-- **DEFINITION**. Reflection of the coordinates in the mask `m`: `x ↦ x xor m`. -/
def reflectMask (m : ι → Bool) (x : ι → Bool) : ι → Bool :=
  fun i => Bool.xor (x i) (m i)

/-! ## Basic properties of `E` and `T` -/

theorem E_add (f g : (ι → Bool) → ℝ) : E (fun x => f x + g x) = E f + E g := by
  simp only [E, Finset.sum_add_distrib, add_div]

theorem E_smul (c : ℝ) (f : (ι → Bool) → ℝ) : E (fun x => c * f x) = c * E f := by
  simp only [E, ← Finset.mul_sum, mul_div_assoc]

/-- The cube has `2 ^ |ι|` points. -/
theorem card_cube : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool]

theorem E_const (c : ℝ) : E (fun _ : ι → Bool => c) = c := by
  rw [E, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ c (pow_ne_zero _ two_ne_zero)

theorem E_mono {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

/-- Strict monotonicity of `E`. -/
theorem E_lt_of_le_of_lt {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) (x₀ : ι → Bool)
    (h₀ : f x₀ < g x₀) : E f < E g :=
  div_lt_div_of_pos_right (Finset.sum_lt_sum (fun x _ => h x) ⟨x₀, Finset.mem_univ _, h₀⟩)
    (by positivity)

/-- `E` of a finite sum of functions. -/
theorem E_sum {α : Type*} (s : Finset α) (F : α → (ι → Bool) → ℝ) :
    E (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, E (F a) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

theorem T_add (ρ : ℝ) (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => f y + g y) x = T ρ f x + T ρ g x := by
  simp only [T, mul_add, Finset.sum_add_distrib]

theorem T_smul (ρ c : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => c * f y) x = c * T ρ f x := by
  simp only [T, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- One coordinate of the kernel sums to one. -/
theorem sum_kfac (ρ : ℝ) (a : Bool) : ∑ b : Bool, kfac ρ a b = 1 := by
  cases a <;> simp [kfac] <;> ring

theorem kfac_comm (ρ : ℝ) (a b : Bool) : kfac ρ a b = kfac ρ b a := by
  cases a <;> cases b <;> rfl

/-- The noise kernel has unit mass: for every real `ρ`, the weights sum to one. (When `|ρ| ≤ 1` the
weights are also nonnegative, so that the kernel is a probability kernel; nonnegativity is not
asserted here.) -/
theorem kernel_sum_one (ρ : ℝ) (x : ι → Bool) : ∑ y : ι → Bool, ∏ i, kfac ρ (x i) (y i) = 1 := by
  have h := Fintype.prod_sum (fun (i : ι) (b : Bool) => kfac ρ (x i) b)
  simp only [sum_kfac, Finset.prod_const_one] at h
  exact h.symm

/-- `T_ρ` fixes constants. -/
theorem T_const (ρ c : ℝ) (x : ι → Bool) : T ρ (fun _ => c) x = c := by
  simp only [T, ← Finset.sum_mul, kernel_sum_one, one_mul]

/-- `T_ρ` preserves expectations. -/
theorem E_T (ρ : ℝ) (f : (ι → Bool) → ℝ) : E (T ρ f) = E f := by
  unfold E T
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ x : ι → Bool, ∏ i, kfac ρ (x i) (y i) = 1 := by
    rw [← kernel_sum_one ρ y]
    exact Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => kfac_comm ρ _ _
  rw [this, one_mul]

/-- For `|ρ| ≤ 1`, `T_ρ` maps `[-1,1]`-valued functions to `[-1,1]`-valued functions. -/
theorem abs_T_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (ι → Bool) → ℝ} (hf : IsBounded f)
    (x : ι → Bool) : |T ρ f x| ≤ 1 := by
  have hk : ∀ a b, 0 ≤ kfac ρ a b := by
    intro a b
    have := abs_le.mp hρ
    unfold kfac
    split_ifs <;> linarith
  have hK : ∀ y : ι → Bool, 0 ≤ ∏ i, kfac ρ (x i) (y i) :=
    fun y => Finset.prod_nonneg fun i _ => hk _ _
  calc |T ρ f x| = |∑ y, (∏ i, kfac ρ (x i) (y i)) * f y| := rfl
    _ ≤ ∑ y, |(∏ i, kfac ρ (x i) (y i)) * f y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : ι → Bool, ∏ i, kfac ρ (x i) (y i) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (hK y)]
        exact mul_le_of_le_one_right (hK y) (hf y)
    _ = 1 := kernel_sum_one ρ x

theorem kfac_neg (ρ : ℝ) (a b : Bool) : kfac (-ρ) a b = kfac ρ (!a) b := by
  cases a <;> cases b <;> simp [kfac] <;> ring

/-- `T_{-ρ} f (x) = T_ρ f (-x)`. -/
theorem T_neg (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T (-ρ) f x = T ρ f (fun i => !x i) := by
  simp only [T, kfac_neg]

omit [Fintype ι] [DecidableEq ι] in
theorem reflectMask_reflectMask (m x : ι → Bool) : reflectMask m (reflectMask m x) = x := by
  funext i
  simp only [reflectMask, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Reflections in a mask permute the cube. -/
theorem sum_comp_reflectMask (m : ι → Bool) (g : (ι → Bool) → ℝ) :
    ∑ x, g (reflectMask m x) = ∑ x, g x :=
  Fintype.sum_bijective (reflectMask m) (Function.Involutive.bijective (reflectMask_reflectMask m))
    _ _ (fun _ => rfl)

/-- Reflections in a mask preserve the uniform measure. -/
theorem E_comp_reflectMask (m : ι → Bool) (g : (ι → Bool) → ℝ) :
    E (fun x => g (reflectMask m x)) = E g := by
  unfold E
  rw [sum_comp_reflectMask]

/-- The map `x ↦ -x` preserves the uniform measure. -/
theorem E_comp_not (g : (ι → Bool) → ℝ) : E (fun x => g (fun i => !x i)) = E g := by
  rw [← E_comp_reflectMask (fun _ => true) g]
  congr 1

theorem kfac_xor (ρ : ℝ) (a b c : Bool) : kfac ρ (Bool.xor a c) (Bool.xor b c) = kfac ρ a b := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Reflections commute with `T`. -/
theorem T_comp_reflectMask (ρ : ℝ) (m : ι → Bool) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => f (reflectMask m y)) x = T ρ f (reflectMask m x) := by
  unfold T
  refine Eq.trans ?_ (sum_comp_reflectMask m _)
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  congr 1
  exact Finset.prod_congr rfl fun i _ => (kfac_xor ρ (x i) (y i) (m i)).symm

/-! ## Walsh expansion -/

omit [Fintype ι] [DecidableEq ι] in
theorem chi_empty (x : ι → Bool) : chi (∅ : Finset ι) x = 1 := by
  simp [chi]

omit [Fintype ι] [DecidableEq ι] in
theorem chi_singleton (i : ι) (x : ι → Bool) : chi {i} x = sgn (x i) := by
  simp [chi]

theorem sgn_eq_or (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

/-- `χ_S` as a product over all coordinates. -/
theorem chi_eq_prod_univ (S : Finset ι) (x : ι → Bool) :
    chi S x = ∏ i, (if i ∈ S then sgn (x i) else 1) := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, chi]

/-- `Σ_x χ_S(x) χ_U(x) = 2^n [S = U]`. -/
theorem sum_chi_mul_chi (S U : Finset ι) :
    ∑ x : ι → Bool, chi S x * chi U x = if S = U then 2 ^ Fintype.card ι else 0 := by
  have h : ∀ x : ι → Bool, chi S x * chi U x =
      ∏ i, ((if i ∈ S then sgn (x i) else 1) * (if i ∈ U then sgn (x i) else 1)) := by
    intro x
    rw [chi_eq_prod_univ, chi_eq_prod_univ, Finset.prod_mul_distrib]
  have h2 := Fintype.prod_sum
    (fun (i : ι) (b : Bool) => (if i ∈ S then sgn b else 1) * (if i ∈ U then sgn b else 1))
  simp only [h]
  rw [← h2]
  have hcoord : ∀ i, ∑ b : Bool, (if i ∈ S then sgn b else 1) * (if i ∈ U then sgn b else 1) =
      if (i ∈ S ↔ i ∈ U) then 2 else 0 := by
    intro i
    by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;>
      norm_num [hS, hU, Fintype.sum_bool, sgn]
  simp only [hcoord]
  split_ifs with hSU
  · subst hSU
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ U) :=
      not_forall.mp fun h => hSU (Finset.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Orthonormality: `E[χ_S χ_T] = [S = T]`. -/
theorem E_chi_mul_chi (S U : Finset ι) :
    E (fun x => chi S x * chi U x) = if S = U then 1 else 0 := by
  unfold E
  rw [sum_chi_mul_chi]
  split_ifs
  · exact div_self (pow_ne_zero _ two_ne_zero)
  · exact zero_div _

/-- `f̂` of a character. -/
theorem fc_chi (S U : Finset ι) : fc (chi S) U = if S = U then 1 else 0 :=
  E_chi_mul_chi S U

theorem kfac_eq (ρ : ℝ) (a b : Bool) : kfac ρ a b = (1 + ρ * (sgn a * sgn b)) / 2 := by
  cases a <;> cases b <;> norm_num [kfac, sgn] <;> ring

omit [DecidableEq ι] in
/-- Walsh expansion of the noise kernel:
`∏_i kfac ρ (x i) (y i) = 2^{-n} Σ_S ρ^{|S|} χ_S(x) χ_S(y)`. -/
theorem kernel_expand (ρ : ℝ) (x y : ι → Bool) :
    ∏ i, kfac ρ (x i) (y i) =
      (∑ S : Finset ι, ρ ^ S.card * chi S x * chi S y) / 2 ^ Fintype.card ι := by
  simp only [kfac_eq]
  rw [Finset.prod_div_distrib, Finset.prod_one_add, Finset.powerset_univ]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    simp only [chi, Finset.prod_mul_distrib, Finset.prod_const]
    ring
  · rw [Finset.prod_const, Finset.card_univ]

/-- Fourier formula for the noise operator: `T_ρ f = Σ_S ρ^{|S|} f̂(S) χ_S`. -/
theorem T_eq_sum_fc (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ f x = ∑ S : Finset ι, ρ ^ S.card * fc f S * chi S x := by
  simp only [T, kernel_expand, fc, E, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun y _ => ?_
  ring

omit [DecidableEq ι] in
/-- At `ρ = 1` the kernel is the indicator of the diagonal. -/
theorem kernel_one (x y : ι → Bool) : ∏ i, kfac 1 (x i) (y i) = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h
    norm_num [kfac]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [kfac, hi])

/-- `T_1` is the identity. -/
theorem T_one (f : (ι → Bool) → ℝ) (x : ι → Bool) : T 1 f x = f x := by
  simp [T, kernel_one]

/-- The Walsh expansion `f = Σ_S f̂(S) χ_S`. -/
theorem fourier_expansion (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = ∑ S : Finset ι, fc f S * chi S x := by
  calc f x = T 1 f x := (T_one f x).symm
    _ = ∑ S : Finset ι, 1 ^ S.card * fc f S * chi S x := T_eq_sum_fc 1 f x
    _ = ∑ S : Finset ι, fc f S * chi S x := by simp

/-- Plancherel: `E[f g] = Σ_S f̂(S) ĝ(S)`. -/
theorem plancherel (f g : (ι → Bool) → ℝ) :
    E (fun x => f x * g x) = ∑ S : Finset ι, fc f S * fc g S := by
  have h : (fun x => f x * g x) = fun x => ∑ S : Finset ι, fc f S * (g x * chi S x) := by
    funext x
    conv_lhs => rw [fourier_expansion f x]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h, E_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [E_smul]
  rfl

/-- `T_ρ χ_S = ρ^{|S|} χ_S`. -/
theorem T_chi (ρ : ℝ) (S : Finset ι) (x : ι → Bool) : T ρ (chi S) x = ρ ^ S.card * chi S x := by
  rw [T_eq_sum_fc]
  simp [fc_chi]

/-- `(T_ρ f)^(S) = ρ^{|S|} f̂(S)`. -/
theorem fc_T (ρ : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) : fc (T ρ f) S = ρ ^ S.card * fc f S := by
  have h : (fun x => T ρ f x * chi S x) =
      fun x => ∑ U : Finset ι, ρ ^ U.card * fc f U * (chi U x * chi S x) := by
    funext x
    rw [T_eq_sum_fc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun U _ => by ring
  show E (fun x => T ρ f x * chi S x) = _
  rw [h, E_sum]
  simp only [E_smul, E_chi_mul_chi]
  simp

/-- `f̂(∅) = E f`. -/
theorem fc_empty (f : (ι → Bool) → ℝ) : fc f ∅ = E f := by
  simp [fc, chi]

/-- For Boolean `f`, `Σ_S f̂(S)² = 1`. -/
theorem sum_fc_sq_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    ∑ S : Finset ι, fc f S ^ 2 = 1 := by
  have h1 : (fun x => f x * f x) = fun _ => (1 : ℝ) := by
    funext x
    rcases hf x with h | h <;> rw [h] <;> norm_num
  have := plancherel f f
  rw [h1, E_const] at this
  simp only [sq]
  exact this.symm

/-- For `f` bounded in absolute value by `1` everywhere, `Σ_S f̂(S)² ≤ 1`. -/
theorem sum_fc_sq_le_one_of_isBounded {f : (ι → Bool) → ℝ} (hf : IsBounded f) :
    ∑ S : Finset ι, fc f S ^ 2 ≤ 1 := by
  have h1 : ∀ x, f x * f x ≤ 1 := by
    intro x
    have h := hf x
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg (f x)]
  have h2 := plancherel f f
  simp only [sq, ← h2]
  calc E (fun x => f x * f x) ≤ E (fun _ => (1 : ℝ)) := E_mono h1
    _ = 1 := E_const 1

/-- `T_ρ` is injective for `ρ ≠ 0`. -/
theorem T_injective {ρ : ℝ} (hρ : ρ ≠ 0) {f g : (ι → Bool) → ℝ} (h : ∀ x, T ρ f x = T ρ g x) :
    f = g := by
  have hfg : ∀ S, fc f S = fc g S := by
    intro S
    have h1 : fc (T ρ f) S = fc (T ρ g) S := by
      have : T ρ f = T ρ g := funext h
      rw [this]
    rw [fc_T, fc_T] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ hρ) h1
  funext x
  rw [fourier_expansion f x, fourier_expansion g x]
  exact Finset.sum_congr rfl fun S _ => by rw [hfg S]

/-- The semigroup law `T_a ∘ T_b = T_{ab}`. -/
theorem T_T (a b : ℝ) (h : (ι → Bool) → ℝ) (x : ι → Bool) : T a (T b h) x = T (a * b) h x := by
  rw [fourier_expansion (T a (T b h)) x, fourier_expansion (T (a * b) h) x]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, fc_T, fc_T, mul_pow]
  ring

end

end Unification.CubeFourier
