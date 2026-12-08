import Unification.ZetaHorizon.ReciprocalSextic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic

/-!
# Genus-3 hyperelliptic curves `y^2 = f(x)` over `𝔽_3` and the `(N_1, N_2) = (4, 10)` fibre

Constructs explicit finite fields `F9` (`|F9| = 9`, `𝔽_3[t]/(t^2 + 1)`) and
`F27` (`|F27| = 27`, `𝔽_3[t]/(t^3 - t + 1)`) as `ZMod 3`-algebras, defines genuine
projective point counts `N1 f`, `N2 f`, `N3 f` of the genus-3 hyperelliptic curve
`y^2 = f(x)` (including the unique smooth point at infinity for odd degree 7), and proves
that across all monic squarefree degree-7 polynomials `f ∈ 𝔽_3[x]` in the `p`-rank-0
cohort (`3 ∣ a_1, a_2, a_3`), **uniquely** the fibre `(N_1, N_2) = (4, 10)` contains
both `9 ∣ a_3` (witness `x^7 + 2`, counts `(4, 10, 28)`) and `¬ (9 ∣ a_3)`
(witness `x^7 + x + 1`, counts `(4, 10, 46)`).

The classical Newton-polygon / roots-of-unity bridge (Manin 1963, Tate 1966, Oort 1991)
is stated explicitly as a named premise (`NewtonPolygonSupersingularBridge`) without
formalizing `p`-adic Dieudonne theory.
-/

namespace Unification.ZetaHorizon

open Polynomial BigOperators

/-! ### Explicit finite extension fields `F9` and `F27` over `ZMod 3` -/

/-- `𝔽_9 = 𝔽_3[t] / (t^2 + 1)` represented as `c0 + c1 * t`. -/
@[ext]
structure F9 where
  c0 : ZMod 3
  c1 : ZMod 3
  deriving DecidableEq

/-- `𝔽_27 = 𝔽_3[t] / (t^3 - t + 1)` (`t^3 = t - 1`) represented as `c0 + c1 * t + c2 * t^2`. -/
@[ext]
structure F27 where
  c0 : ZMod 3
  c1 : ZMod 3
  c2 : ZMod 3
  deriving DecidableEq

namespace F9

instance : Fintype F9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.c0, x.c1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

theorem card_eq : Fintype.card F9 = 9 := by decide

def zero : F9 := ⟨0, 0⟩
def one : F9 := ⟨1, 0⟩
def add (x y : F9) : F9 := ⟨x.c0 + y.c0, x.c1 + y.c1⟩
def neg (x : F9) : F9 := ⟨-x.c0, -x.c1⟩
def mul (x y : F9) : F9 := ⟨x.c0 * y.c0 - x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0⟩

instance : Zero F9 := ⟨zero⟩
instance : One F9 := ⟨one⟩
instance : Add F9 := ⟨add⟩
instance : Neg F9 := ⟨neg⟩
instance : Mul F9 := ⟨mul⟩

@[simp] theorem zero_c0 : (0 : F9).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : F9).c1 = 0 := rfl
@[simp] theorem one_c0 : (1 : F9).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : F9).c1 = 0 := rfl
@[simp] theorem add_c0 (x y : F9) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem add_c1 (x y : F9) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem neg_c0 (x : F9) : (-x).c0 = -x.c0 := rfl
@[simp] theorem neg_c1 (x : F9) : (-x).c1 = -x.c1 := rfl
@[simp] theorem mul_c0 (x y : F9) : (x * y).c0 = x.c0 * y.c0 - x.c1 * y.c1 := rfl
@[simp] theorem mul_c1 (x y : F9) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl

instance : CommRing F9 where
  add := (· + ·)
  add_assoc := fun a b c ↦ by ext <;> simp <;> ring
  zero := 0
  zero_add := fun a ↦ by ext <;> simp
  add_zero := fun a ↦ by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  zsmul := zsmulRec
  neg_add_cancel := fun a ↦ by ext <;> simp
  add_comm := fun a b ↦ by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib := fun a b c ↦ by ext <;> simp <;> ring
  right_distrib := fun a b c ↦ by ext <;> simp <;> ring
  zero_mul := fun a ↦ by ext <;> simp
  mul_zero := fun a ↦ by ext <;> simp
  mul_assoc := fun a b c ↦ by ext <;> simp <;> ring
  one := 1
  one_mul := fun a ↦ by ext <;> simp
  mul_one := fun a ↦ by ext <;> simp
  mul_comm := fun a b ↦ by ext <;> simp <;> ring

/-- Inverse in `𝔽_9`: `x⁻¹ = x^7` for `x ≠ 0`. -/
def inv (x : F9) : F9 := if x = 0 then 0 else x ^ 7

private theorem mul_inv_cancel_aux : ∀ x : F9, x ≠ 0 → x * inv x = 1 := by decide

instance : Field F9 where
  inv := inv
  mul_inv_cancel := mul_inv_cancel_aux
  inv_zero := by simp [inv]
  exists_pair_ne := ⟨0, 1, by decide⟩
  nnqsmul := _
  qsmul := _

def ofZMod : ZMod 3 →+* F9 where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance : Algebra (ZMod 3) F9 := ofZMod.toAlgebra

/-- Frobenius endomorphism `x ↦ x^3 = ⟨c0, -c1⟩` on `F9`. -/
def frob : F9 →ₐ[ZMod 3] F9 where
  toFun x := ⟨x.c0, -x.c1⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring
  commutes' c := by revert c; decide

/-- Closed-form count of square roots of `z` in `F9`. -/
def sqCount (z : F9) : ℕ :=
  if z.c0 = 0 ∧ z.c1 = 0 then 1
  else if z.c0 = 0 ∨ z.c1 = 0 then 2
  else 0

theorem card_sqrt_eq (z : F9) : Fintype.card { y : F9 // y ^ 2 = z } = sqCount z := by
  revert z
  decide

theorem sqCount_frob (z : F9) : sqCount (frob z) = sqCount z := by
  revert z
  decide

end F9

namespace F27

instance : Fintype F27 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3)
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun x ↦ (x.c0, x.c1, x.c2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

theorem card_eq : Fintype.card F27 = 27 := by decide

def zero : F27 := ⟨0, 0, 0⟩
def one : F27 := ⟨1, 0, 0⟩
def add (x y : F27) : F27 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
def neg (x : F27) : F27 := ⟨-x.c0, -x.c1, -x.c2⟩

/-- Multiplication in `𝔽_3[t] / (t^3 - t + 1)` using `t^3 = t - 1` and `t^4 = t^2 - t`. -/
def mul (x y : F27) : F27 :=
  let d0 := x.c0 * y.c0
  let d1 := x.c0 * y.c1 + x.c1 * y.c0
  let d2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let d3 := x.c1 * y.c2 + x.c2 * y.c1
  let d4 := x.c2 * y.c2
  ⟨d0 - d3, d1 + d3 - d4, d2 + d4⟩

instance : Zero F27 := ⟨zero⟩
instance : One F27 := ⟨one⟩
instance : Add F27 := ⟨add⟩
instance : Neg F27 := ⟨neg⟩
instance : Mul F27 := ⟨mul⟩

@[simp] theorem zero_c0 : (0 : F27).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : F27).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : F27).c2 = 0 := rfl
@[simp] theorem one_c0 : (1 : F27).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : F27).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : F27).c2 = 0 := rfl
@[simp] theorem add_c0 (x y : F27) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem add_c1 (x y : F27) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_c2 (x y : F27) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem neg_c0 (x : F27) : (-x).c0 = -x.c0 := rfl
@[simp] theorem neg_c1 (x : F27) : (-x).c1 = -x.c1 := rfl
@[simp] theorem neg_c2 (x : F27) : (-x).c2 = -x.c2 := rfl
@[simp] theorem mul_c0 (x y : F27) :
    (x * y).c0 = x.c0 * y.c0 - (x.c1 * y.c2 + x.c2 * y.c1) := rfl
@[simp] theorem mul_c1 (x y : F27) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) - x.c2 * y.c2 := rfl
@[simp] theorem mul_c2 (x y : F27) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c2 := rfl

instance : CommRing F27 where
  add := (· + ·)
  add_assoc := fun a b c ↦ by ext <;> simp <;> ring
  zero := 0
  zero_add := fun a ↦ by ext <;> simp
  add_zero := fun a ↦ by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  zsmul := zsmulRec
  neg_add_cancel := fun a ↦ by ext <;> simp
  add_comm := fun a b ↦ by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib := fun a b c ↦ by ext <;> simp <;> ring
  right_distrib := fun a b c ↦ by ext <;> simp <;> ring
  zero_mul := fun a ↦ by ext <;> simp
  mul_zero := fun a ↦ by ext <;> simp
  mul_assoc := fun a b c ↦ by ext <;> simp <;> ring
  one := 1
  one_mul := fun a ↦ by ext <;> simp
  mul_one := fun a ↦ by ext <;> simp
  mul_comm := fun a b ↦ by ext <;> simp <;> ring

/-- Inverse in `𝔽_27`: `x⁻¹ = x^25` for `x ≠ 0`, computed by repeated squaring via `F27.mul`. -/
def inv (x : F27) : F27 :=
  if x = 0 then 0
  else
    let x2 := mul x x
    let x4 := mul x2 x2
    let x8 := mul x4 x4
    let x16 := mul x8 x8
    mul (mul x16 x8) x

private theorem mul_inv_cancel_aux : ∀ x : F27, x ≠ 0 → x * inv x = 1 := by decide

instance : Field F27 where
  inv := inv
  mul_inv_cancel := mul_inv_cancel_aux
  inv_zero := by simp [inv]
  exists_pair_ne := ⟨0, 1, by decide⟩
  nnqsmul := _
  qsmul := _

def ofZMod : ZMod 3 →+* F27 where
  toFun c := ⟨c, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance : Algebra (ZMod 3) F27 := ofZMod.toAlgebra

/-- Linear formula for Frobenius `x ↦ x^3` on `F27`:
`(c0 + c1 t + c2 t^2)^3 = (c0 - c1 + c2) + (c1 + c2) t + c2 t^2`. -/
def frobFun (x : F27) : F27 := ⟨x.c0 - x.c1 + x.c2, x.c1 + x.c2, x.c2⟩

private theorem frobFun_mul (x y : F27) : frobFun (x * y) = frobFun x * frobFun y := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  ext <;> simp only [frobFun, mul_c0, mul_c1, mul_c2]
  · linear_combination (x.c2 * y.c2) * h3
  · linear_combination (x.c1 * y.c1 - x.c2 * y.c2) * h3
  · linear_combination -(x.c2 * y.c2) * h3

/-- Frobenius endomorphism on `F27` as a `ZMod 3`-algebra endomorphism. -/
def frob : F27 →ₐ[ZMod 3] F27 where
  toFun := frobFun
  map_one' := by ext <;> simp [frobFun]
  map_mul' := frobFun_mul
  map_zero' := by ext <;> simp [frobFun]
  map_add' x y := by ext <;> simp [frobFun] <;> ring
  commutes' c := by revert c; decide

/-- Explicit count of square roots of `z` in `F27`. -/
def sqCount (z : F27) : ℕ :=
  match z.c0.val, z.c1.val, z.c2.val with
  | 0, 0, 0 => 1
  | 0, 0, 1 | 0, 1, 1 | 0, 2, 0 | 0, 2, 1
  | 1, 0, 0 | 1, 1, 1 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2
  | 2, 0, 1 | 2, 0, 2 | 2, 2, 0 => 2
  | _, _, _ => 0

theorem card_sqrt_eq (z : F27) : Fintype.card { y : F27 // y ^ 2 = z } = sqCount z := by
  revert z
  decide

theorem sqCount_frob (z : F27) : sqCount (frob z) = sqCount z := by
  revert z
  decide

end F27

/-! ### Genuine point counts `N_1, N_2, N_3` and Weil coefficients `a_1, a_2, a_3` -/

/-- Exact count of `𝔽_3`-square roots of `z ∈ 𝔽_3`. -/
def f3SqCount (z : ZMod 3) : ℕ :=
  match z.val with
  | 0 => 1
  | 1 => 2
  | _ => 0

theorem f3_card_sqrt_eq (z : ZMod 3) :
    Fintype.card { y : ZMod 3 // y ^ 2 = z } = f3SqCount z := by
  revert z
  decide

/-- Projective point count `#C(K) = 1 + #{(x, y) ∈ K × K | y^2 = f(x)}` of `y^2 = f(x)`. -/
noncomputable def curvePointCount (K : Type*) [Fintype K] [Field K] [DecidableEq K]
    [Algebra (ZMod 3) K] (f : (ZMod 3)[X]) : ℕ :=
  1 + Fintype.card { p : K × K // p.2 ^ 2 = aeval p.1 f }

private theorem curvePointCount_eq_sum (K : Type*) [Fintype K] [Field K] [DecidableEq K]
    [Algebra (ZMod 3) K] (f : (ZMod 3)[X]) :
    curvePointCount K f = 1 + ∑ x : K, Fintype.card { y : K // y ^ 2 = aeval x f } := by
  unfold curvePointCount
  congr 1
  let e : { p : K × K // p.2 ^ 2 = aeval p.1 f } ≃ Σ x : K, { y : K // y ^ 2 = aeval x f } :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, h⟩⟩
      invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨⟨x, y⟩, h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]

noncomputable def N1 (f : (ZMod 3)[X]) : ℕ := curvePointCount (ZMod 3) f
noncomputable def N2 (f : (ZMod 3)[X]) : ℕ := curvePointCount F9 f
noncomputable def N3 (f : (ZMod 3)[X]) : ℕ := curvePointCount F27 f

/-- Traces `S_m = 3^m + 1 - N_m` and Weil coefficients `(a_1, a_2, a_3)` from `(N_1, N_2, N_3)`. -/
noncomputable def trace1 (f : (ZMod 3)[X]) : ℤ := 4 - (N1 f : ℤ)
noncomputable def trace2 (f : (ZMod 3)[X]) : ℤ := 10 - (N2 f : ℤ)
noncomputable def trace3 (f : (ZMod 3)[X]) : ℤ := 28 - (N3 f : ℤ)

noncomputable def weilA1 (f : (ZMod 3)[X]) : ℤ := -trace1 f
noncomputable def weilA2 (f : (ZMod 3)[X]) : ℤ := (trace1 f ^ 2 - trace2 f) / 2
noncomputable def weilA3 (f : (ZMod 3)[X]) : ℤ :=
  (-trace3 f - weilA1 f * trace2 f - weilA2 f * trace1 f) / 3

/-- The `p`-rank-0 cohort of monic squarefree degree-7 hyperelliptic curves over `𝔽_3`. -/
def InCohort (f : (ZMod 3)[X]) : Prop :=
  f.Monic ∧ f.natDegree = 7 ∧ Squarefree f ∧
    3 ∣ weilA1 f ∧ 3 ∣ weilA2 f ∧ 3 ∣ weilA3 f

/-- A fibre `(n₁, n₂)` is mixed when it contains cohort curves both with `9 ∣ a_3` and `¬ (9 ∣ a_3)`. -/
def IsMixedFibre (n₁ n₂ : ℕ) : Prop :=
  (∃ f : (ZMod 3)[X], InCohort f ∧ N1 f = n₁ ∧ N2 f = n₂ ∧ 9 ∣ weilA3 f) ∧
  (∃ f : (ZMod 3)[X], InCohort f ∧ N1 f = n₁ ∧ N2 f = n₂ ∧ ¬ (9 ∣ weilA3 f))

/-! ### Zero-overhead pure-`Nat` mod-3 evaluators and exact equivalence to `N1, N2, N3` -/

/-- Monic degree-7 polynomial `X^7 + c6 X^6 + ... + c0` over `ZMod 3`. -/
noncomputable def monicDeg7 (c0 c1 c2 c3 c4 c5 c6 : ZMod 3) : (ZMod 3)[X] :=
  X ^ 7 + C c6 * X ^ 6 + C c5 * X ^ 5 + C c4 * X ^ 4 +
    C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0

/-- Every monic degree-7 polynomial over `ZMod 3` has the form `monicDeg7 c0 ... c6`. -/
theorem eq_monicDeg7_of_monic_deg7 {f : (ZMod 3)[X]} (hm : f.Monic) (hd : f.natDegree = 7) :
    f = monicDeg7 (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3)
      (f.coeff 4) (f.coeff 5) (f.coeff 6) := by
  ext n
  have hlc : f.coeff 7 = 1 := by
    rw [← hd]
    exact hm.leadingCoeff
  have hgt : ∀ k, 7 < k → f.coeff k = 0 := fun k hk ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  unfold monicDeg7
  rcases lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp [coeff_X_pow, hlc]
  · rw [hgt n (by omega)]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    have h7 : n ≠ 7 := by omega
    have h6 : n ≠ 6 := by omega
    have h5 : n ≠ 5 := by omega
    have h4 : n ≠ 4 := by omega
    have h3 : n ≠ 3 := by omega
    have h2 : n ≠ 2 := by omega
    have h1 : 1 ≠ n := by omega
    have h0 : n ≠ 0 := by omega
    simp [h7, h6, h5, h4, h3, h2, h1, h0]

/-- Pure-`Nat` Horner evaluator in `𝔽_3` (values in `{0, 1, 2}`). -/
def evalF3Nat (c0 c1 c2 c3 c4 c5 c6 x : ℕ) : ℕ :=
  (((((((x + c6) * x + c5) * x + c4) * x + c3) * x + c2) * x + c1) * x + c0) % 3

def sqF3Nat (z : ℕ) : ℕ := match z % 3 with | 0 => 1 | 1 => 2 | _ => 0

def evalF9Step (p : ℕ × ℕ) (x0 x1 c : ℕ) : ℕ × ℕ :=
  ((p.1 * x0 + 2 * p.2 * x1 + c) % 3, (p.1 * x1 + p.2 * x0) % 3)

/-- Pure-`Nat` Horner evaluator of `monicDeg7` in `𝔽_9`. -/
def evalF9Nat (c0 c1 c2 c3 c4 c5 c6 x0 x1 : ℕ) : ℕ × ℕ :=
  let p := ((x0 + c6) % 3, x1 % 3)
  let p := evalF9Step p x0 x1 c5
  let p := evalF9Step p x0 x1 c4
  let p := evalF9Step p x0 x1 c3
  let p := evalF9Step p x0 x1 c2
  let p := evalF9Step p x0 x1 c1
  evalF9Step p x0 x1 c0

def sqF9Nat (p : ℕ × ℕ) : ℕ :=
  match p.1 % 3, p.2 % 3 with
  | 0, 0 => 1
  | 0, _ => 2
  | _, 0 => 2
  | _, _ => 0

def evalF27Step (p : ℕ × ℕ × ℕ) (x0 x1 x2 c : ℕ) : ℕ × ℕ × ℕ :=
  let a0 := p.1
  let a1 := p.2.1
  let a2 := p.2.2
  let d0 := a0 * x0
  let d1 := a0 * x1 + a1 * x0
  let d2 := a0 * x2 + a1 * x1 + a2 * x0
  let d3 := a1 * x2 + a2 * x1
  let d4 := a2 * x2
  ((d0 + 2 * d3 + c) % 3, (d1 + d3 + 2 * d4) % 3, (d2 + d4) % 3)

/-- Pure-`Nat` Horner evaluator of `monicDeg7` in `𝔽_27`. -/
def evalF27Nat (c0 c1 c2 c3 c4 c5 c6 x0 x1 x2 : ℕ) : ℕ × ℕ × ℕ :=
  let p := ((x0 + c6) % 3, x1 % 3, x2 % 3)
  let p := evalF27Step p x0 x1 x2 c5
  let p := evalF27Step p x0 x1 x2 c4
  let p := evalF27Step p x0 x1 x2 c3
  let p := evalF27Step p x0 x1 x2 c2
  let p := evalF27Step p x0 x1 x2 c1
  evalF27Step p x0 x1 x2 c0

def sqF27Nat (p : ℕ × ℕ × ℕ) : ℕ :=
  match p.1 % 3, p.2.1 % 3, p.2.2 % 3 with
  | 0, 0, 0 => 1
  | 0, 0, 1 | 0, 1, 1 | 0, 2, 0 | 0, 2, 1
  | 1, 0, 0 | 1, 1, 1 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2
  | 2, 0, 1 | 2, 0, 2 | 2, 2, 0 => 2
  | _, _, _ => 0

/-- Fast pure-`Nat` orbit-reduced `N1`, `N2`, `N3` evaluators. -/
def fastN1Nat (c0 c1 c2 c3 c4 c5 c6 : ℕ) : ℕ :=
  1 + sqF3Nat (evalF3Nat c0 c1 c2 c3 c4 c5 c6 0)
    + sqF3Nat (evalF3Nat c0 c1 c2 c3 c4 c5 c6 1)
    + sqF3Nat (evalF3Nat c0 c1 c2 c3 c4 c5 c6 2)

def fastN2Nat (c0 c1 c2 c3 c4 c5 c6 : ℕ) : ℕ :=
  let ev := evalF9Nat c0 c1 c2 c3 c4 c5 c6
  1 + sqF9Nat (ev 0 0) + sqF9Nat (ev 1 0) + sqF9Nat (ev 2 0) +
    2 * (sqF9Nat (ev 0 1) + sqF9Nat (ev 1 1) + sqF9Nat (ev 2 1))

def fastN3Nat (c0 c1 c2 c3 c4 c5 c6 : ℕ) : ℕ :=
  let ev := evalF27Nat c0 c1 c2 c3 c4 c5 c6
  1 + sqF27Nat (ev 0 0 0) + sqF27Nat (ev 1 0 0) + sqF27Nat (ev 2 0 0) +
    3 * (sqF27Nat (ev 0 0 1) + sqF27Nat (ev 0 0 2) +
         sqF27Nat (ev 0 1 0) + sqF27Nat (ev 0 1 1) +
         sqF27Nat (ev 0 1 2) + sqF27Nat (ev 0 2 0) +
         sqF27Nat (ev 1 0 1) + sqF27Nat (ev 1 1 2))

private theorem zmod3_cast_val (c : ZMod 3) : ((c.val : ℕ) : ZMod 3) = c :=
  ZMod.natCast_zmod_val c

private theorem evalF3Nat_eq (c0 c1 c2 c3 c4 c5 c6 x : ZMod 3) :
    f3SqCount (aeval x (monicDeg7 c0 c1 c2 c3 c4 c5 c6)) =
      sqF3Nat (evalF3Nat c0.val c1.val c2.val c3.val c4.val c5.val c6.val x.val) := by
  have hval : (aeval x (monicDeg7 c0 c1 c2 c3 c4 c5 c6)).val =
      evalF3Nat c0.val c1.val c2.val c3.val c4.val c5.val c6.val x.val := by
    have hhorner : aeval x (monicDeg7 c0 c1 c2 c3 c4 c5 c6) =
        ((((((x + c6) * x + c5) * x + c4) * x + c3) * x + c2) * x + c1) * x + c0 := by
      have hid : ∀ c : ZMod 3, algebraMap (ZMod 3) (ZMod 3) c = c := fun _ ↦ rfl
      simp only [monicDeg7, map_add, map_mul, map_pow, aeval_X, aeval_C, hid]
      ring
    rw [hhorner]
    have hcast : (((((((((x.val + c6.val) * x.val + c5.val) * x.val + c4.val) * x.val + c3.val) *
        x.val + c2.val) * x.val + c1.val) * x.val + c0.val : ℕ) : ZMod 3)) =
        ((((((x + c6) * x + c5) * x + c4) * x + c3) * x + c2) * x + c1) * x + c0 := by
      simp only [Nat.cast_add, Nat.cast_mul, zmod3_cast_val]
    rw [← hcast, ZMod.val_natCast, evalF3Nat]
  unfold f3SqCount sqF3Nat
  rw [hval, evalF3Nat, Nat.mod_mod]

private theorem evalF9Step_eq (a x : F9) (c : ZMod 3) :
    evalF9Step (a.c0.val, a.c1.val) x.c0.val x.c1.val c.val =
      ((a * x + F9.ofZMod c).c0.val, (a * x + F9.ofZMod c).c1.val) := by
  have h2 : ((2 : ℕ) : ZMod 3) = -1 := by decide
  unfold evalF9Step
  refine Prod.ext ?_ ?_
  · symm
    change (a.c0 * x.c0 - a.c1 * x.c1 + c).val = _
    have hcast : (((a.c0.val * x.c0.val + 2 * a.c1.val * x.c1.val + c.val : ℕ) : ZMod 3)) =
        a.c0 * x.c0 - a.c1 * x.c1 + c := by
      simp only [Nat.cast_add, Nat.cast_mul, zmod3_cast_val, h2]
      ring
    rw [← hcast, ZMod.val_natCast]
  · symm
    change (a.c0 * x.c1 + a.c1 * x.c0 + 0).val = _
    have hcast : (((a.c0.val * x.c1.val + a.c1.val * x.c0.val : ℕ) : ZMod 3)) =
        a.c0 * x.c1 + a.c1 * x.c0 + 0 := by
      simp only [Nat.cast_add, Nat.cast_mul, zmod3_cast_val, add_zero]
    rw [← hcast, ZMod.val_natCast]

private theorem evalF9Nat_eq (c0 c1 c2 c3 c4 c5 c6 : ZMod 3) (x : F9) :
    F9.sqCount (aeval x (monicDeg7 c0 c1 c2 c3 c4 c5 c6)) =
      sqF9Nat (evalF9Nat c0.val c1.val c2.val c3.val c4.val c5.val c6.val x.c0.val x.c1.val) := by
  have hhorner : aeval x (monicDeg7 c0 c1 c2 c3 c4 c5 c6) =
      ((((((x + F9.ofZMod c6) * x + F9.ofZMod c5) * x + F9.ofZMod c4) * x + F9.ofZMod c3) * x +
        F9.ofZMod c2) * x + F9.ofZMod c1) * x + F9.ofZMod c0 := by
    have ha : ∀ c : ZMod 3, algebraMap (ZMod 3) F9 c = F9.ofZMod c := fun _ ↦ rfl
    simp only [monicDeg7, map_add, map_mul, map_pow, aeval_X, aeval_C, ha]
    ring
  rw [hhorner]
  set r6 : F9 := x + F9.ofZMod c6
  set r5 : F9 := r6 * x + F9.ofZMod c5
  set r4 : F9 := r5 * x + F9.ofZMod c4
  set r3 : F9 := r4 * x + F9.ofZMod c3
  set r2 : F9 := r3 * x + F9.ofZMod c2
  set r1 : F9 := r2 * x + F9.ofZMod c1
  set r0 : F9 := r1 * x + F9.ofZMod c0
  have h6 : ((x.c0.val + c6.val) % 3, x.c1.val % 3) = (r6.c0.val, r6.c1.val) := by
    refine Prod.ext ?_ ?_
    · symm; change (x.c0 + c6).val = _
      have hc : (((x.c0.val + c6.val : ℕ) : ZMod 3)) = x.c0 + c6 := by
        simp only [Nat.cast_add, zmod3_cast_val]
      rw [← hc, ZMod.val_natCast]
    · symm; change (x.c1 + 0).val = _
      rw [add_zero, Nat.mod_eq_of_lt x.c1.val_lt]
  have heq : evalF9Nat c0.val c1.val c2.val c3.val c4.val c5.val c6.val x.c0.val x.c1.val =
      (r0.c0.val, r0.c1.val) := by
    unfold evalF9Nat
    dsimp only
    rw [h6, evalF9Step_eq r6 x c5, evalF9Step_eq r5 x c4, evalF9Step_eq r4 x c3,
        evalF9Step_eq r3 x c2, evalF9Step_eq r2 x c1, evalF9Step_eq r1 x c0]
  rw [heq]
  have hsq : ∀ z : F9, F9.sqCount z = sqF9Nat (z.c0.val, z.c1.val) := by decide
  exact hsq r0

private theorem evalF27Step_eq (a x : F27) (c : ZMod 3) :
    evalF27Step (a.c0.val, a.c1.val, a.c2.val) x.c0.val x.c1.val x.c2.val c.val =
      ((a * x + F27.ofZMod c).c0.val, (a * x + F27.ofZMod c).c1.val, (a * x + F27.ofZMod c).c2.val) := by
  have h2 : ((2 : ℕ) : ZMod 3) = -1 := by decide
  unfold evalF27Step
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · symm
    change (a.c0 * x.c0 - (a.c1 * x.c2 + a.c2 * x.c1) + c).val = _
    have hcast : (((a.c0.val * x.c0.val + 2 * (a.c1.val * x.c2.val + a.c2.val * x.c1.val) +
        c.val : ℕ) : ZMod 3)) = a.c0 * x.c0 - (a.c1 * x.c2 + a.c2 * x.c1) + c := by
      simp only [Nat.cast_add, Nat.cast_mul, zmod3_cast_val, h2]
      ring
    rw [← hcast, ZMod.val_natCast]
  · symm
    change (a.c0 * x.c1 + a.c1 * x.c0 + (a.c1 * x.c2 + a.c2 * x.c1) - a.c2 * x.c2 + 0).val = _
    have hcast : (((a.c0.val * x.c1.val + a.c1.val * x.c0.val +
        (a.c1.val * x.c2.val + a.c2.val * x.c1.val) + 2 * (a.c2.val * x.c2.val) : ℕ) : ZMod 3)) =
        a.c0 * x.c1 + a.c1 * x.c0 + (a.c1 * x.c2 + a.c2 * x.c1) - a.c2 * x.c2 + 0 := by
      simp only [Nat.cast_add, Nat.cast_mul, zmod3_cast_val, h2]
      ring
    rw [← hcast, ZMod.val_natCast]
  · symm
    change (a.c0 * x.c2 + a.c1 * x.c1 + a.c2 * x.c0 + a.c2 * x.c2 + 0).val = _
    have hcast : (((a.c0.val * x.c2.val + a.c1.val * x.c1.val + a.c2.val * x.c0.val +
        a.c2.val * x.c2.val : ℕ) : ZMod 3)) =
        a.c0 * x.c2 + a.c1 * x.c1 + a.c2 * x.c0 + a.c2 * x.c2 + 0 := by
      simp only [Nat.cast_add, Nat.cast_mul, zmod3_cast_val, add_zero]
    rw [← hcast, ZMod.val_natCast]

private theorem evalF27Nat_eq (c0 c1 c2 c3 c4 c5 c6 : ZMod 3) (x : F27) :
    F27.sqCount (aeval x (monicDeg7 c0 c1 c2 c3 c4 c5 c6)) =
      sqF27Nat (evalF27Nat c0.val c1.val c2.val c3.val c4.val c5.val c6.val
        x.c0.val x.c1.val x.c2.val) := by
  have hhorner : aeval x (monicDeg7 c0 c1 c2 c3 c4 c5 c6) =
      ((((((x + F27.ofZMod c6) * x + F27.ofZMod c5) * x + F27.ofZMod c4) * x + F27.ofZMod c3) * x +
        F27.ofZMod c2) * x + F27.ofZMod c1) * x + F27.ofZMod c0 := by
    have ha : ∀ c : ZMod 3, algebraMap (ZMod 3) F27 c = F27.ofZMod c := fun _ ↦ rfl
    simp only [monicDeg7, map_add, map_mul, map_pow, aeval_X, aeval_C, ha]
    ring
  rw [hhorner]
  set r6 : F27 := x + F27.ofZMod c6
  set r5 : F27 := r6 * x + F27.ofZMod c5
  set r4 : F27 := r5 * x + F27.ofZMod c4
  set r3 : F27 := r4 * x + F27.ofZMod c3
  set r2 : F27 := r3 * x + F27.ofZMod c2
  set r1 : F27 := r2 * x + F27.ofZMod c1
  set r0 : F27 := r1 * x + F27.ofZMod c0
  have h6 : ((x.c0.val + c6.val) % 3, x.c1.val % 3, x.c2.val % 3) =
      (r6.c0.val, r6.c1.val, r6.c2.val) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · symm; change (x.c0 + c6).val = _
      have hc : (((x.c0.val + c6.val : ℕ) : ZMod 3)) = x.c0 + c6 := by
        simp only [Nat.cast_add, zmod3_cast_val]
      rw [← hc, ZMod.val_natCast]
    · symm; change (x.c1 + 0).val = _
      rw [add_zero, Nat.mod_eq_of_lt x.c1.val_lt]
    · symm; change (x.c2 + 0).val = _
      rw [add_zero, Nat.mod_eq_of_lt x.c2.val_lt]
  have heq : evalF27Nat c0.val c1.val c2.val c3.val c4.val c5.val c6.val
      x.c0.val x.c1.val x.c2.val = (r0.c0.val, r0.c1.val, r0.c2.val) := by
    unfold evalF27Nat
    dsimp only
    rw [h6, evalF27Step_eq r6 x c5, evalF27Step_eq r5 x c4, evalF27Step_eq r4 x c3,
        evalF27Step_eq r3 x c2, evalF27Step_eq r2 x c1, evalF27Step_eq r1 x c0]
  rw [heq]
  have hsq : ∀ z : F27, F27.sqCount z = sqF27Nat (z.c0.val, z.c1.val, z.c2.val) := by decide
  exact hsq r0

theorem N1_monicDeg7 (c0 c1 c2 c3 c4 c5 c6 : ZMod 3) :
    N1 (monicDeg7 c0 c1 c2 c3 c4 c5 c6) =
      fastN1Nat c0.val c1.val c2.val c3.val c4.val c5.val c6.val := by
  rw [N1, curvePointCount_eq_sum]
  simp_rw [f3_card_sqrt_eq, evalF3Nat_eq]
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
    show (1 : ZMod 3) ≠ 2 by decide, or_self, not_false_eq_true]
  unfold fastN1Nat
  have h0 : (0 : ZMod 3).val = 0 := rfl
  have h1 : (1 : ZMod 3).val = 1 := rfl
  have h2 : (2 : ZMod 3).val = 2 := rfl
  rw [h0, h1, h2]
  omega

theorem N2_monicDeg7 (c0 c1 c2 c3 c4 c5 c6 : ZMod 3) :
    N2 (monicDeg7 c0 c1 c2 c3 c4 c5 c6) =
      fastN2Nat c0.val c1.val c2.val c3.val c4.val c5.val c6.val := by
  let f := monicDeg7 c0 c1 c2 c3 c4 c5 c6
  have hfrob : ∀ x : F9, F9.sqCount (aeval (F9.frob x) f) = F9.sqCount (aeval x f) := by
    intro x
    rw [Polynomial.aeval_algHom_apply F9.frob x f, F9.sqCount_frob]
  let reps : List F9 := [⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩]
  let all9 : List F9 := [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] ++ reps ++ reps.map F9.frob
  have hnodup : all9.Nodup := by decide
  have hlen : all9.length = Fintype.card F9 := by decide
  have hsum_eq : ∀ g : F9 → ℕ, ∑ x : F9, g x = (all9.map g).sum := by
    intro g
    have hfin : (Finset.univ : Finset F9) = all9.toFinset := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [List.toFinset_card_of_nodup hnodup, hlen, Finset.card_univ]
    rw [hfin, List.sum_toFinset _ hnodup]
  rw [N2, curvePointCount_eq_sum]
  simp_rw [F9.card_sqrt_eq]
  rw [hsum_eq]
  simp only [all9, reps, List.map_append, List.sum_append, List.map_map,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hfrob ⟨0, 1⟩, hfrob ⟨1, 1⟩, hfrob ⟨2, 1⟩]
  simp only [f, evalF9Nat_eq, fastN2Nat]
  have h0 : (0 : ZMod 3).val = 0 := rfl
  have h1 : (1 : ZMod 3).val = 1 := rfl
  have h2 : (2 : ZMod 3).val = 2 := rfl
  simp only [h0, h1, h2]
  omega

private def idxF27 (x : F27) : ℕ := x.c0.val * 9 + x.c1.val * 3 + x.c2.val

theorem N3_monicDeg7 (c0 c1 c2 c3 c4 c5 c6 : ZMod 3) :
    N3 (monicDeg7 c0 c1 c2 c3 c4 c5 c6) =
      fastN3Nat c0.val c1.val c2.val c3.val c4.val c5.val c6.val := by
  let f := monicDeg7 c0 c1 c2 c3 c4 c5 c6
  have hfrob : ∀ x : F27, F27.sqCount (aeval (F27.frobFun x) f) = F27.sqCount (aeval x f) := by
    intro x
    change F27.sqCount (aeval (F27.frob x) f) = _
    rw [Polynomial.aeval_algHom_apply F27.frob x f, F27.sqCount_frob]
  have hfrob2 : ∀ x : F27,
      F27.sqCount (aeval (F27.frobFun (F27.frobFun x)) f) = F27.sqCount (aeval x f) := by
    intro x
    rw [hfrob, hfrob]
  let reps : List F27 :=
    [⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩,
     ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩]
  let all27 : List F27 :=
    [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨2, 0, 0⟩] ++
      reps ++ reps.map F27.frobFun ++ reps.map (fun x ↦ F27.frobFun (F27.frobFun x))
  have hnodup : all27.Nodup := List.Nodup.of_map idxF27 (by decide)
  have hlen : all27.length = Fintype.card F27 := by
    rw [F27.card_eq]
    rfl
  have hsum_eq : ∀ g : F27 → ℕ, ∑ x : F27, g x = (all27.map g).sum := by
    intro g
    have hfin : (Finset.univ : Finset F27) = all27.toFinset := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [List.toFinset_card_of_nodup hnodup, hlen, Finset.card_univ]
    rw [hfin, List.sum_toFinset _ hnodup]
  rw [N3, curvePointCount_eq_sum]
  simp_rw [F27.card_sqrt_eq]
  rw [hsum_eq]
  simp only [all27, reps, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hfrob ⟨0, 0, 1⟩, hfrob ⟨0, 0, 2⟩, hfrob ⟨0, 1, 0⟩, hfrob ⟨0, 1, 1⟩,
      hfrob ⟨0, 1, 2⟩, hfrob ⟨0, 2, 0⟩, hfrob ⟨1, 0, 1⟩, hfrob ⟨1, 1, 2⟩,
      hfrob2 ⟨0, 0, 1⟩, hfrob2 ⟨0, 0, 2⟩, hfrob2 ⟨0, 1, 0⟩, hfrob2 ⟨0, 1, 1⟩,
      hfrob2 ⟨0, 1, 2⟩, hfrob2 ⟨0, 2, 0⟩, hfrob2 ⟨1, 0, 1⟩, hfrob2 ⟨1, 1, 2⟩]
  simp only [f, evalF27Nat_eq, fastN3Nat]
  have h0 : (0 : ZMod 3).val = 0 := rfl
  have h1 : (1 : ZMod 3).val = 1 := rfl
  have h2 : (2 : ZMod 3).val = 2 := rfl
  simp only [h0, h1, h2]
  omega

/-! ### Exhaustive kernel-checked verification over all `3^7 = 2187` polynomials -/

/-- Pure-`Nat` checker: every monic degree-7 polynomial `(c0, ..., c6)` over `𝔽_3`
with `3 ∣ a_1, a_2, a_3` and `(N_1, N_2) ≠ (4, 10)` satisfies `9 ∣ a_3 ↔ (N_1 = 4 ∧ N_2 = 16)`. -/
def checkOneCurveNat (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Bool :=
  let n1 : ℤ := fastN1Nat c0 c1 c2 c3 c4 c5 c6
  let s1 := 4 - n1
  let a1 := -s1
  if decide (a1 % 3 ≠ 0) then true
  else
    let n2 : ℤ := fastN2Nat c0 c1 c2 c3 c4 c5 c6
    let s2 := 10 - n2
    let a2 := (s1 * s1 - s2) / 2
    if decide (a2 % 3 ≠ 0) then true
    else if decide (n1 = 4 ∧ n2 = 10) then true
    else
      let n3 : ℤ := fastN3Nat c0 c1 c2 c3 c4 c5 c6
      let s3 := 28 - n3
      let a3 := (-s3 - a1 * s2 - a2 * s1) / 3
      if decide (a3 % 3 ≠ 0) then true
      else decide ((a3 % 9 = 0) ↔ (n1 = 4 ∧ n2 = 16))

/-- Check a slice of `3^5 = 243` curves for fixed `(c6, c5) ∈ {0, 1, 2}^2`. -/
def checkSliceC65 (c6 c5 : ℕ) : Bool :=
  let zs : List ℕ := [0, 1, 2]
  zs.all fun c4 ↦ zs.all fun c3 ↦
    zs.all fun c2 ↦ zs.all fun c1 ↦ zs.all fun c0 ↦
      checkOneCurveNat c0 c1 c2 c3 c4 c5 c6

private theorem slice_0_0 : checkSliceC65 0 0 = true := by decide
private theorem slice_0_1 : checkSliceC65 0 1 = true := by decide
private theorem slice_0_2 : checkSliceC65 0 2 = true := by decide
private theorem slice_1_0 : checkSliceC65 1 0 = true := by decide
private theorem slice_1_1 : checkSliceC65 1 1 = true := by decide
private theorem slice_1_2 : checkSliceC65 1 2 = true := by decide
private theorem slice_2_0 : checkSliceC65 2 0 = true := by decide
private theorem slice_2_1 : checkSliceC65 2 1 = true := by decide
private theorem slice_2_2 : checkSliceC65 2 2 = true := by decide

private theorem zmod3_val_mem (c : ZMod 3) : c.val ∈ ([0, 1, 2] : List ℕ) := by
  have h := c.val_lt
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem checkOneCurveNat_all (c0 c1 c2 c3 c4 c5 c6 : ZMod 3) :
    checkOneCurveNat c0.val c1.val c2.val c3.val c4.val c5.val c6.val = true := by
  have h6 : c6.val = 0 ∨ c6.val = 1 ∨ c6.val = 2 := by have := c6.val_lt; omega
  have h5 : c5.val = 0 ∨ c5.val = 1 ∨ c5.val = 2 := by have := c5.val_lt; omega
  have hslice : checkSliceC65 c6.val c5.val = true := by
    rcases h6 with h6 | h6 | h6 <;> rcases h5 with h5 | h5 | h5 <;> rw [h6, h5]
    · exact slice_0_0
    · exact slice_0_1
    · exact slice_0_2
    · exact slice_1_0
    · exact slice_1_1
    · exact slice_1_2
    · exact slice_2_0
    · exact slice_2_1
    · exact slice_2_2
  unfold checkSliceC65 at hslice
  simp only [List.all_eq_true] at hslice
  exact hslice c4.val (zmod3_val_mem c4) c3.val (zmod3_val_mem c3)
    c2.val (zmod3_val_mem c2) c1.val (zmod3_val_mem c1) c0.val (zmod3_val_mem c0)

/-- Pure integer helper decoupling `checkOneCurveNat` from `N1, N2, N3` unfolding. -/
private theorem checkOneCurveNat_extract (n1 n2 n3 : ℕ)
    (hchk :
      (let s1 : ℤ := 4 - (n1 : ℤ)
       let a1 : ℤ := -s1
       if decide (a1 % 3 ≠ 0) then true
       else
         let s2 : ℤ := 10 - (n2 : ℤ)
         let a2 : ℤ := (s1 * s1 - s2) / 2
         if decide (a2 % 3 ≠ 0) then true
         else if decide ((n1 : ℤ) = 4 ∧ (n2 : ℤ) = 10) then true
         else
           let s3 : ℤ := 28 - (n3 : ℤ)
           let a3 : ℤ := (-s3 - a1 * s2 - a2 * s1) / 3
           if decide (a3 % 3 ≠ 0) then true
           else decide ((a3 % 9 = 0) ↔ ((n1 : ℤ) = 4 ∧ (n2 : ℤ) = 16))) = true)
    (ha1 : 3 ∣ -(4 - (n1 : ℤ)))
    (ha2 : 3 ∣ ((4 - (n1 : ℤ)) ^ 2 - (10 - (n2 : ℤ))) / 2)
    (ha3 : 3 ∣ (-(28 - (n3 : ℤ)) - (-(4 - (n1 : ℤ))) * (10 - (n2 : ℤ)) -
      (((4 - (n1 : ℤ)) ^ 2 - (10 - (n2 : ℤ))) / 2) * (4 - (n1 : ℤ))) / 3)
    (hne : ¬ (n1 = 4 ∧ n2 = 10)) :
    9 ∣ (-(28 - (n3 : ℤ)) - (-(4 - (n1 : ℤ))) * (10 - (n2 : ℤ)) -
      (((4 - (n1 : ℤ)) ^ 2 - (10 - (n2 : ℤ))) / 2) * (4 - (n1 : ℤ))) / 3 ↔
      (n1 = 4 ∧ n2 = 16) := by
  dsimp only at hchk
  have hsq : (4 - (n1 : ℤ)) * (4 - (n1 : ℤ)) = (4 - (n1 : ℤ)) ^ 2 := (sq _).symm
  rw [hsq] at hchk
  have hm1 : (-(4 - (n1 : ℤ))) % 3 = 0 := Int.emod_eq_zero_of_dvd ha1
  have hm2 : (((4 - (n1 : ℤ)) ^ 2 - (10 - (n2 : ℤ))) / 2) % 3 = 0 := Int.emod_eq_zero_of_dvd ha2
  have hm3 : ((-(28 - (n3 : ℤ)) - (-(4 - (n1 : ℤ))) * (10 - (n2 : ℤ)) -
      (((4 - (n1 : ℤ)) ^ 2 - (10 - (n2 : ℤ))) / 2) * (4 - (n1 : ℤ))) / 3) % 3 = 0 :=
    Int.emod_eq_zero_of_dvd ha3
  have hneZ : ¬ ((n1 : ℤ) = 4 ∧ (n2 : ℤ) = 10) := by omega
  simp only [hm1, hm2, hm3, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
    ↓reduceIte, decide_eq_false hneZ, decide_eq_true_eq] at hchk
  rw [Int.dvd_iff_emod_eq_zero]
  exact ⟨fun h ↦ by have := hchk.mp h; omega, fun h ↦ hchk.mpr (by omega)⟩

/-- Outside the `(4, 10)` fibre, `(N_1, N_2)` uniquely determines `9 ∣ a_3` on the cohort. -/
theorem cohort_non410_div9_iff {f : (ZMod 3)[X]} (hc : InCohort f)
    (hne : ¬ (N1 f = 4 ∧ N2 f = 10)) :
    9 ∣ weilA3 f ↔ (N1 f = 4 ∧ N2 f = 16) := by
  rcases hc with ⟨hm, hd, _, ha1, ha2, ha3⟩
  have hfeq := eq_monicDeg7_of_monic_deg7 hm hd
  have hchk := checkOneCurveNat_all (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3)
    (f.coeff 4) (f.coeff 5) (f.coeff 6)
  have hN1 : N1 f = fastN1Nat (f.coeff 0).val (f.coeff 1).val (f.coeff 2).val (f.coeff 3).val
      (f.coeff 4).val (f.coeff 5).val (f.coeff 6).val := by
    conv_lhs => rw [hfeq]
    exact N1_monicDeg7 _ _ _ _ _ _ _
  have hN2 : N2 f = fastN2Nat (f.coeff 0).val (f.coeff 1).val (f.coeff 2).val (f.coeff 3).val
      (f.coeff 4).val (f.coeff 5).val (f.coeff 6).val := by
    conv_lhs => rw [hfeq]
    exact N2_monicDeg7 _ _ _ _ _ _ _
  have hN3 : N3 f = fastN3Nat (f.coeff 0).val (f.coeff 1).val (f.coeff 2).val (f.coeff 3).val
      (f.coeff 4).val (f.coeff 5).val (f.coeff 6).val := by
    conv_lhs => rw [hfeq]
    exact N3_monicDeg7 _ _ _ _ _ _ _
  unfold checkOneCurveNat at hchk
  dsimp only at hchk
  rw [← hN1, ← hN2, ← hN3] at hchk
  exact checkOneCurveNat_extract (N1 f) (N2 f) (N3 f) hchk ha1 ha2 ha3 hne

/-! ### Explicit witnesses on the `(4, 10)` fibre: `x^7 + 2` and `x^7 + x + 1` -/

/-- Witness 1: `f₁(x) = x^7 + 2` over `𝔽_3` (supersingular stratum, `9 ∣ a_3`). -/
noncomputable def witnessPoly1 : (ZMod 3)[X] := monicDeg7 2 0 0 0 0 0 0

/-- Witness 2: `f₂(x) = x^7 + x + 1` over `𝔽_3` (non-supersingular `p`-rank-0 stratum, `¬ 9 ∣ a_3`). -/
noncomputable def witnessPoly2 : (ZMod 3)[X] := monicDeg7 1 1 0 0 0 0 0

theorem witnessPoly1_eq : witnessPoly1 = X ^ 7 + C (2 : ZMod 3) := by
  simp [witnessPoly1, monicDeg7]

theorem witnessPoly2_eq : witnessPoly2 = X ^ 7 + X + 1 := by
  simp [witnessPoly2, monicDeg7]

theorem witnessPoly1_monic : witnessPoly1.Monic := by
  rw [witnessPoly1_eq]; monicity!

theorem witnessPoly1_natDegree : witnessPoly1.natDegree = 7 := by
  rw [witnessPoly1_eq]; compute_degree!

theorem witnessPoly1_squarefree : Squarefree witnessPoly1 := by
  rw [← PerfectField.separable_iff_squarefree, Polynomial.Separable, witnessPoly1_eq]
  refine ⟨C (2 : ZMod 3), X, ?_⟩
  have h7 : ((7 : ℕ) : ZMod 3) = 1 := by decide
  have hderiv : Polynomial.derivative (X ^ 7 + C (2 : ZMod 3)) = X ^ 6 := by
    simp only [derivative_add, derivative_X_pow, derivative_C, add_zero, h7, map_one, one_mul]
  rw [hderiv]
  have h3 : C (2 : ZMod 3) + 1 = 0 := by
    rw [← map_one C, ← map_add]
    have : (2 : ZMod 3) + 1 = 0 := by decide
    rw [this, map_zero]
  have h22 : C (2 : ZMod 3) * C (2 : ZMod 3) = 1 := by
    rw [← map_mul]
    have : (2 : ZMod 3) * 2 = 1 := by decide
    rw [this, map_one]
  linear_combination X ^ 7 * h3 + h22

theorem witnessPoly2_monic : witnessPoly2.Monic := by
  rw [witnessPoly2_eq]; monicity!

theorem witnessPoly2_natDegree : witnessPoly2.natDegree = 7 := by
  rw [witnessPoly2_eq]; compute_degree!

theorem witnessPoly2_squarefree : Squarefree witnessPoly2 := by
  rw [← PerfectField.separable_iff_squarefree, Polynomial.Separable, witnessPoly2_eq]
  refine ⟨1, -X, ?_⟩
  have h7 : ((7 : ℕ) : ZMod 3) = 1 := by decide
  have hderiv : Polynomial.derivative (X ^ 7 + X + (1 : (ZMod 3)[X])) = X ^ 6 + 1 := by
    simp only [derivative_add, derivative_X_pow, derivative_X, derivative_one, add_zero,
      h7, map_one, one_mul]
  rw [hderiv]
  ring

theorem witnessPoly1_counts :
    N1 witnessPoly1 = 4 ∧ N2 witnessPoly1 = 10 ∧ N3 witnessPoly1 = 28 := by
  simp only [witnessPoly1, N1_monicDeg7, N2_monicDeg7, N3_monicDeg7]
  decide

theorem witnessPoly2_counts :
    N1 witnessPoly2 = 4 ∧ N2 witnessPoly2 = 10 ∧ N3 witnessPoly2 = 46 := by
  simp only [witnessPoly2, N1_monicDeg7, N2_monicDeg7, N3_monicDeg7]
  decide

theorem witnessPoly1_weil :
    weilA1 witnessPoly1 = 0 ∧ weilA2 witnessPoly1 = 0 ∧ weilA3 witnessPoly1 = 0 := by
  rcases witnessPoly1_counts with ⟨h1, h2, h3⟩
  simp [weilA1, weilA2, weilA3, trace1, trace2, trace3, h1, h2, h3]

theorem witnessPoly2_weil :
    weilA1 witnessPoly2 = 0 ∧ weilA2 witnessPoly2 = 0 ∧ weilA3 witnessPoly2 = 6 := by
  rcases witnessPoly2_counts with ⟨h1, h2, h3⟩
  simp [weilA1, weilA2, weilA3, trace1, trace2, trace3, h1, h2, h3]

theorem witnessPoly1_inCohort : InCohort witnessPoly1 := by
  rcases witnessPoly1_weil with ⟨ha1, ha2, ha3⟩
  exact ⟨witnessPoly1_monic, witnessPoly1_natDegree, witnessPoly1_squarefree,
    by rw [ha1]; exact dvd_zero 3,
    by rw [ha2]; exact dvd_zero 3,
    by rw [ha3]; exact dvd_zero 3⟩

theorem witnessPoly2_inCohort : InCohort witnessPoly2 := by
  rcases witnessPoly2_weil with ⟨ha1, ha2, ha3⟩
  exact ⟨witnessPoly2_monic, witnessPoly2_natDegree, witnessPoly2_squarefree,
    by rw [ha1]; exact dvd_zero 3,
    by rw [ha2]; exact dvd_zero 3,
    by rw [ha3]; decide⟩

/-- Main Target B theorem: restricted to the `3 ∣ a_1, a_2, a_3` cohort of monic squarefree
degree-7 hyperelliptic curves `y^2 = f(x)` over `𝔽_3`, **exact** fibre `(N_1, N_2) = (4, 10)`
contains both `9 ∣ a_3` and `¬ (9 ∣ a_3)`. -/
theorem mixed_fibre_iff (n₁ n₂ : ℕ) :
    IsMixedFibre n₁ n₂ ↔ n₁ = 4 ∧ n₂ = 10 := by
  constructor
  · rintro ⟨⟨f₁, hc₁, h1₁, h2₁, hdiv₁⟩, ⟨f₂, hc₂, h1₂, h2₂, hndiv₂⟩⟩
    by_contra hne
    have hne₁ : ¬ (N1 f₁ = 4 ∧ N2 f₁ = 10) := by rwa [h1₁, h2₁]
    have hne₂ : ¬ (N1 f₂ = 4 ∧ N2 f₂ = 10) := by rwa [h1₂, h2₂]
    have hiff₁ := cohort_non410_div9_iff hc₁ hne₁
    have hiff₂ := cohort_non410_div9_iff hc₂ hne₂
    have h416 : N1 f₁ = 4 ∧ N2 f₁ = 16 := hiff₁.mp hdiv₁
    have h416₂ : N1 f₂ = 4 ∧ N2 f₂ = 16 := by omega
    exact hndiv₂ (hiff₂.mpr h416₂)
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨witnessPoly1, witnessPoly1_inCohort, witnessPoly1_counts.1, witnessPoly1_counts.2.1,
        by rw [witnessPoly1_weil.2.2]; exact dvd_zero 9⟩,
      ⟨witnessPoly2, witnessPoly2_inCohort, witnessPoly2_counts.1, witnessPoly2_counts.2.1,
        by rw [witnessPoly2_weil.2.2]; decide⟩⟩

/-! ### Cited named premise: Newton-polygon / roots-of-unity bridge -/

/-- All six normalized roots `α / √3` of the Weil sextic are roots of unity. -/
def NormalizedRootsAreRootsOfUnity (a₁ a₂ a₃ : ℤ) : Prop :=
  ∀ z : ℂ, aeval z (sexticPoly 3 a₁ a₂ a₃) = 0 → ∃ k : ℕ, 0 < k ∧ (z / (Real.sqrt 3 : ℂ)) ^ k = 1

/-- **NAMED PREMISE (Manin 1963; Tate 1966; Oort 1991, Honda–Tate / Newton-polygon bridge):**
For a smooth genus-3 curve over `𝔽_3` with Weil coefficients `(a_1, a_2, a_3)` satisfying
`3 ∣ a_1, a_2, a_3` (`p`-rank 0), the `3`-adic Newton polygon of `P(u)` has pure slope `1/2`
(all normalized Frobenius eigenvalues `α_i / √3` are roots of unity, i.e., the Jacobian is
supersingular) if and only if `9 ∣ a_3` (otherwise `v_3(a_3) = 1 < 3/2`, yielding slopes
`{1/3, 2/3}`). Stated explicitly as a named premise and not proved here. -/
def NewtonPolygonSupersingularBridge : Prop :=
  ∀ f : (ZMod 3)[X], InCohort f →
    (NormalizedRootsAreRootsOfUnity (weilA1 f) (weilA2 f) (weilA3 f) ↔ 9 ∣ weilA3 f)

/-- Conditional consequence (given `NewtonPolygonSupersingularBridge`):
`(N_1, N_2) = (4, 10)` is the unique fibre in the `p`-rank-0 cohort where the 2-step count
record `(N_1, N_2)` fails to separate supersingular curves (all `α_i / √3` roots of unity)
from non-supersingular curves. -/
theorem supersingular_unseparated_fibre_iff
    (hbridge : NewtonPolygonSupersingularBridge) (n₁ n₂ : ℕ) :
    ((∃ f, InCohort f ∧ N1 f = n₁ ∧ N2 f = n₂ ∧
        NormalizedRootsAreRootsOfUnity (weilA1 f) (weilA2 f) (weilA3 f)) ∧
     (∃ f, InCohort f ∧ N1 f = n₁ ∧ N2 f = n₂ ∧
        ¬ NormalizedRootsAreRootsOfUnity (weilA1 f) (weilA2 f) (weilA3 f))) ↔
    n₁ = 4 ∧ n₂ = 10 := by
  rw [← mixed_fibre_iff n₁ n₂]
  unfold IsMixedFibre
  constructor
  · rintro ⟨⟨f₁, hc₁, h1₁, h2₁, hs₁⟩, ⟨f₂, hc₂, h1₂, h2₂, hns₂⟩⟩
    exact ⟨⟨f₁, hc₁, h1₁, h2₁, (hbridge f₁ hc₁).mp hs₁⟩,
           ⟨f₂, hc₂, h1₂, h2₂, fun h ↦ hns₂ ((hbridge f₂ hc₂).mpr h)⟩⟩
  · rintro ⟨⟨f₁, hc₁, h1₁, h2₁, hd₁⟩, ⟨f₂, hc₂, h1₂, h2₂, hnd₂⟩⟩
    exact ⟨⟨f₁, hc₁, h1₁, h2₁, (hbridge f₁ hc₁).mpr hd₁⟩,
           ⟨f₂, hc₂, h1₂, h2₂, fun h ↦ hnd₂ ((hbridge f₂ hc₂).mp h)⟩⟩

end Unification.ZetaHorizon

#print axioms Unification.ZetaHorizon.F9.card_eq
#print axioms Unification.ZetaHorizon.F27.card_eq
#print axioms Unification.ZetaHorizon.eq_monicDeg7_of_monic_deg7
#print axioms Unification.ZetaHorizon.N1_monicDeg7
#print axioms Unification.ZetaHorizon.N2_monicDeg7
#print axioms Unification.ZetaHorizon.N3_monicDeg7
#print axioms Unification.ZetaHorizon.cohort_non410_div9_iff
#print axioms Unification.ZetaHorizon.witnessPoly1_squarefree
#print axioms Unification.ZetaHorizon.witnessPoly2_squarefree
#print axioms Unification.ZetaHorizon.witnessPoly1_counts
#print axioms Unification.ZetaHorizon.witnessPoly2_counts
#print axioms Unification.ZetaHorizon.witnessPoly1_weil
#print axioms Unification.ZetaHorizon.witnessPoly2_weil
#print axioms Unification.ZetaHorizon.mixed_fibre_iff
#print axioms Unification.ZetaHorizon.supersingular_unseparated_fibre_iff
