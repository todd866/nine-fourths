import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Unification.S3ClosureGeneral

/-!
# The κ projector on spin 8 ⊗ spin 1 → spin 7

Text: `turbulence-ninefourths/docs/S3_NONCOMPACT_PROOF.md` §5.2, and the explicit check
`check/s3_nogo_numbers.py` (`operator_identity`). The main no-go uses one channel:
orbital spin `ℓ = 8`, frame spin `s = 1`, total right spin `b = 7` (record type `(8,7)`,
doubled label `highType = (16,14)`).

## What is proved

Over `ℚ`, in the Chevalley basis of `sl₂` (`[H,E] = 2E`, `[H,F] = -2F`, `[E,F] = H`),

`V₈ ⊗ V₁ = U₉ ⊕ U₈ ⊕ U₇`

with highest weights `18, 16, 14`. On `U₇` the frame operators `Σ` (the spin-1 factor)
and the total generators `J` satisfy

`P ∘ Σ ∘ P = κ • P ∘ J ∘ P`, `κ = -1/8`.

`P` is the projection onto `U₇` along `U₈ ⊕ U₉`. The same scalar is `kappa 8 1 7`.
It is unchanged by `J_z = H/2`, `J₊ = E`, `J₋ = F`, and by the real-skew generators of the
note, because both sides of the identity scale by the same factor.

Generators act by the sparse coordinate rules `E e_k = k e_{k-1}`, `F e_k = (2j-k) e_{k+1}`,
`H e_k = (2j-2k) e_k`. Identities on the 51-dimensional tensor are one rational polynomial
per weight, closed by `ring`. The scalar `κ` is read off the weight-14 line.

## What this does to `KillingPairing`

`KillingPairing.killing` is the frame bracket in the Killing type. It does not use `κ`.

`KillingPairing.cross` is existence of two fields of type `(8,7)` whose bracket is not
contained in the other record types. Text §5 derives it from three pieces:

1. §5.1: for divergence-free fields, `⟨[f,g], Eᵢ⟩ = -c ⟨f, Σᵢ g⟩`.
2. §5.2: `P Σᵢ P = κ • P Jᵢ P` for the projection onto right spin 7, with
   `κ = -1/8 ≠ 0`. The unprojected discrepancy can lie in the complement:
   `(frameE - κ • E) v7 = 2 • v8 ≠ 0` by `errE_v7` and `v8_ne`.
3. The realisation of record type `(8,7)` as this submodule, and a field `g` in it
   with nonzero self-pairing of `Jᵢ g` under the form in §5.1.

Piece 2 is `projector_identity`. Its algebraic consequence is `killingComponent_ne_zero`:
a bilinear form vanishing on the complement pairs `Σ` with `κ` times `J`, so
`-c ⟪Jg, Σ g⟫ ≠ 0` when `c ≠ 0` and `⟪Jg, Jg⟫ ≠ 0`. Pieces 1 and 3 use smooth vector
fields on `S³` and are not data of `S3RecordModel`. `cross` stays a field of the named input.

Every proof here is complete, and every theorem rests on Lean's standard logical basis only
(`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option maxHeartbeats 2000000

namespace Unification.S3Kappa

open Module LinearMap Submodule

/-! ## Coordinate action of `sl₂` -/

def raise {n : ℕ} (i : Fin n) (f : Fin n → ℚ) : ℚ :=
  if h : (i : ℕ) + 1 < n then (((i : ℕ) + 1 : ℕ) : ℚ) * f ⟨(i : ℕ) + 1, h⟩ else 0

def lower {n : ℕ} (i : Fin n) (f : Fin n → ℚ) : ℚ :=
  if h : 0 < (i : ℕ) then ((n : ℚ) - ((i : ℕ) : ℚ)) * f ⟨(i : ℕ) - 1, by omega⟩ else 0

def weight {n : ℕ} (i : Fin n) (f : Fin n → ℚ) : ℚ :=
  ((n : ℚ) - 1 - 2 * ((i : ℕ) : ℚ)) * f i

abbrev V := Fin 17 × Fin 3 → ℚ

def leftRaise (v : V) : V := fun p => raise p.1 (fun k => v (k, p.2))
def rightRaise (v : V) : V := fun p => raise p.2 (fun a => v (p.1, a))
def leftLower (v : V) : V := fun p => lower p.1 (fun k => v (k, p.2))
def rightLower (v : V) : V := fun p => lower p.2 (fun a => v (p.1, a))
def leftWeight (v : V) : V := fun p => weight p.1 (fun k => v (k, p.2))
def rightWeight (v : V) : V := fun p => weight p.2 (fun a => v (p.1, a))

def applyE (v : V) : V := fun p => leftRaise v p + rightRaise v p
def applyF (v : V) : V := fun p => leftLower v p + rightLower v p
def applyH (v : V) : V := fun p => leftWeight v p + rightWeight v p
def applyFrameE (v : V) : V := rightRaise v
def applyFrameF (v : V) : V := rightLower v
def applyFrameH (v : V) : V := rightWeight v

lemma rat_smul (c x : ℚ) : c • x = c * x := rfl

/-! The Chevalley relations, one polynomial per bidegree. -/

lemma commHE (v : V) (k : Fin 17) (a : Fin 3) :
    applyH (applyE v) (k, a) - applyE (applyH v) (k, a) = 2 * applyE v (k, a) := by
  fin_cases k <;> fin_cases a <;>
    simp [applyH, applyE, leftWeight, rightWeight, leftRaise, rightRaise, weight, raise] <;> ring

lemma commHF (v : V) (k : Fin 17) (a : Fin 3) :
    applyH (applyF v) (k, a) - applyF (applyH v) (k, a) = -2 * applyF v (k, a) := by
  fin_cases k <;> fin_cases a <;>
    simp [applyH, applyF, leftWeight, rightWeight, leftLower, rightLower, weight, lower] <;> ring

lemma commEF (v : V) (k : Fin 17) (a : Fin 3) :
    applyE (applyF v) (k, a) - applyF (applyE v) (k, a) = applyH v (k, a) := by
  fin_cases k <;> fin_cases a <;>
    simp [applyE, applyF, applyH, leftRaise, rightRaise, leftLower, rightLower, leftWeight,
      rightWeight, raise, lower, weight] <;> ring

lemma comm_E_frameF (v : V) (k : Fin 17) (a : Fin 3) :
    applyE (applyFrameF v) (k, a) - applyFrameF (applyE v) (k, a) = applyFrameH v (k, a) := by
  fin_cases k <;> fin_cases a <;>
    simp [applyE, applyFrameF, applyFrameH, leftRaise, rightRaise, rightLower, rightWeight,
      raise, lower, weight] <;> ring

lemma comm_F_frameH (v : V) (k : Fin 17) (a : Fin 3) :
    applyF (applyFrameH v) (k, a) - applyFrameH (applyF v) (k, a) = 2 * applyFrameF v (k, a) := by
  fin_cases k <;> fin_cases a <;>
    simp [applyF, applyFrameH, applyFrameF, leftLower, rightLower, rightWeight, leftWeight,
      lower, weight] <;> ring

lemma comm_F_frameE (v : V) (k : Fin 17) (a : Fin 3) :
    applyF (applyFrameE v) (k, a) - applyFrameE (applyF v) (k, a) = -applyFrameH v (k, a) := by
  fin_cases k <;> fin_cases a <;>
    simp [applyF, applyFrameE, applyFrameH, leftLower, rightLower, rightRaise, rightWeight,
      lower, raise, weight] <;> ring

lemma comm_F_frameF (v : V) (k : Fin 17) (a : Fin 3) :
    applyF (applyFrameF v) (k, a) = applyFrameF (applyF v) (k, a) := by
  fin_cases k <;> fin_cases a <;>
    simp [applyF, applyFrameF, leftLower, rightLower, lower] <;> ring

def E : V →ₗ[ℚ] V where
  toFun := applyE
  map_add' v w := by
    ext ⟨k, a⟩
    simp only [applyE, leftRaise, rightRaise, Pi.add_apply, raise]
    split_ifs <;> ring
  map_smul' c v := by
    ext ⟨k, a⟩
    simp only [applyE, leftRaise, rightRaise, Pi.smul_apply, RingHom.id_apply, rat_smul, raise]
    split_ifs <;> ring

def F : V →ₗ[ℚ] V where
  toFun := applyF
  map_add' v w := by
    ext ⟨k, a⟩
    simp only [applyF, leftLower, rightLower, Pi.add_apply, lower]
    split_ifs <;> ring
  map_smul' c v := by
    ext ⟨k, a⟩
    simp only [applyF, leftLower, rightLower, Pi.smul_apply, RingHom.id_apply, rat_smul, lower]
    split_ifs <;> ring

def H : V →ₗ[ℚ] V where
  toFun := applyH
  map_add' v w := by
    ext ⟨k, a⟩
    simp only [applyH, leftWeight, rightWeight, Pi.add_apply, weight]
    ring
  map_smul' c v := by
    ext ⟨k, a⟩
    simp only [applyH, leftWeight, rightWeight, Pi.smul_apply, RingHom.id_apply, rat_smul, weight]
    ring

def frameE : V →ₗ[ℚ] V where
  toFun := applyFrameE
  map_add' v w := by
    ext ⟨k, a⟩
    simp only [applyFrameE, rightRaise, Pi.add_apply, raise]
    split_ifs <;> ring
  map_smul' c v := by
    ext ⟨k, a⟩
    simp only [applyFrameE, rightRaise, Pi.smul_apply, RingHom.id_apply, rat_smul, raise]
    split_ifs <;> ring

def frameF : V →ₗ[ℚ] V where
  toFun := applyFrameF
  map_add' v w := by
    ext ⟨k, a⟩
    simp only [applyFrameF, rightLower, Pi.add_apply, lower]
    split_ifs <;> ring
  map_smul' c v := by
    ext ⟨k, a⟩
    simp only [applyFrameF, rightLower, Pi.smul_apply, RingHom.id_apply, rat_smul, lower]
    split_ifs <;> ring

def frameH : V →ₗ[ℚ] V where
  toFun := applyFrameH
  map_add' v w := by
    ext ⟨k, a⟩
    simp only [applyFrameH, rightWeight, Pi.add_apply, weight]
    ring
  map_smul' c v := by
    ext ⟨k, a⟩
    simp only [applyFrameH, rightWeight, Pi.smul_apply, RingHom.id_apply, rat_smul, weight]
    ring

@[simp] lemma E_apply (v : V) : E v = applyE v := rfl
@[simp] lemma F_apply (v : V) : F v = applyF v := rfl
@[simp] lemma H_apply (v : V) : H v = applyH v := rfl
@[simp] lemma frameE_apply (v : V) : frameE v = applyFrameE v := rfl
@[simp] lemma frameF_apply (v : V) : frameF v = applyFrameF v := rfl
@[simp] lemma frameH_apply (v : V) : frameH v = applyFrameH v := rfl

lemma H_on_F (v : V) : H (F v) = F (H v) - (2 : ℚ) • F v := by
  ext ⟨k, a⟩
  simp only [H_apply, F_apply, Pi.sub_apply, Pi.smul_apply, rat_smul]
  linarith [commHF v k a]

lemma E_on_F (v : V) : E (F v) = F (E v) + H v := by
  ext ⟨k, a⟩
  simp only [E_apply, F_apply, H_apply, Pi.add_apply]
  linarith [commEF v k a]

lemma frameH_on_F (v : V) : frameH (F v) = F (frameH v) - (2 : ℚ) • frameF v := by
  ext ⟨k, a⟩
  simp only [frameH_apply, F_apply, frameF_apply, Pi.sub_apply, Pi.smul_apply, rat_smul]
  linarith [comm_F_frameH v k a]

lemma frameE_on_F (v : V) : frameE (F v) = F (frameE v) + frameH v := by
  ext ⟨k, a⟩
  simp only [frameE_apply, F_apply, frameH_apply, Pi.add_apply]
  linarith [comm_F_frameE v k a]

lemma frameF_on_F (v : V) : frameF (F v) = F (frameF v) := by
  ext ⟨k, a⟩
  simp only [frameF_apply, F_apply]
  exact (comm_F_frameF v k a).symm

lemma H_coord (v : V) (k : Fin 17) (a : Fin 3) :
    H v (k, a) = ((18 : ℚ) - 2 * ((((k : ℕ) + (a : ℕ) : ℕ) : ℚ))) * v (k, a) := by
  simp only [H_apply, applyH, leftWeight, rightWeight, weight, Nat.cast_add]
  ring

lemma E_coord (v : V) (k : Fin 17) (a : Fin 3) :
    E v (k, a) =
      (if h : (k : ℕ) + 1 < 17 then (((k : ℕ) + 1 : ℕ) : ℚ) * v (⟨(k : ℕ) + 1, h⟩, a) else 0) +
      (if h : (a : ℕ) + 1 < 3 then (((a : ℕ) + 1 : ℕ) : ℚ) * v (k, ⟨(a : ℕ) + 1, h⟩) else 0) := by
  rfl

/-! ## Highest-weight lines -/

def eVec (k : Fin 17) (a : Fin 3) : V :=
  fun p => if p.1 = k ∧ p.2 = a then 1 else 0

def v7 : V := eVec 0 2 + (-2 : ℚ) • eVec 1 1 + eVec 2 0
def v8 : V := eVec 0 1 + (-1 : ℚ) • eVec 1 0
def v9 : V := eVec 0 0

def kappaSpin7 : ℚ := -1 / 8

lemma applyE_v7 : applyE v7 = 0 := by
  ext ⟨k, a⟩
  fin_cases k <;> fin_cases a <;>
    simp [applyE, leftRaise, rightRaise, raise, v7, eVec, Pi.smul_apply, rat_smul] <;> norm_num

lemma applyH_v7 : applyH v7 = (14 : ℚ) • v7 := by
  ext ⟨k, a⟩
  fin_cases k <;> fin_cases a <;>
    simp [applyH, leftWeight, rightWeight, weight, v7, eVec, Pi.smul_apply, rat_smul] <;> norm_num

lemma applyE_v8 : applyE v8 = 0 := by
  ext ⟨k, a⟩
  fin_cases k <;> fin_cases a <;>
    simp [applyE, leftRaise, rightRaise, raise, v8, eVec, Pi.smul_apply, rat_smul] <;> norm_num

lemma applyH_v8 : applyH v8 = (16 : ℚ) • v8 := by
  ext ⟨k, a⟩
  fin_cases k <;> fin_cases a <;>
    simp [applyH, leftWeight, rightWeight, weight, v8, eVec, Pi.smul_apply, rat_smul] <;> norm_num

lemma applyE_v9 : applyE v9 = 0 := by
  ext ⟨k, a⟩
  fin_cases k <;> fin_cases a <;>
    simp [applyE, leftRaise, rightRaise, raise, v9, eVec, Pi.smul_apply, rat_smul] <;> norm_num

lemma applyH_v9 : applyH v9 = (18 : ℚ) • v9 := by
  ext ⟨k, a⟩
  fin_cases k <;> fin_cases a <;>
    simp [applyH, leftWeight, rightWeight, weight, v9, eVec, Pi.smul_apply, rat_smul] <;> norm_num

lemma E_v7 : E v7 = 0 := by simpa using applyE_v7
lemma H_v7 : H v7 = (14 : ℚ) • v7 := by simpa using applyH_v7
lemma E_v8 : E v8 = 0 := by simpa using applyE_v8
lemma H_v8 : H v8 = (16 : ℚ) • v8 := by simpa using applyH_v8
lemma E_v9 : E v9 = 0 := by simpa using applyE_v9
lemma H_v9 : H v9 = (18 : ℚ) • v9 := by simpa using applyH_v9

lemma v7_ne : v7 ≠ 0 := by
  intro h
  have := congr_fun h ((0 : Fin 17), (2 : Fin 3))
  simp [v7, eVec, Pi.smul_apply, rat_smul] at this

lemma v8_ne : v8 ≠ 0 := by
  intro h
  have := congr_fun h ((0 : Fin 17), (1 : Fin 3))
  simp [v8, eVec, Pi.smul_apply, rat_smul] at this

lemma v9_ne : v9 ≠ 0 := by
  intro h
  have := congr_fun h ((0 : Fin 17), (0 : Fin 3))
  simp [v9, eVec] at this

/-! ## Lowering strings -/

def string (v0 : V) : ℕ → V
  | 0 => v0
  | n + 1 => F (string v0 n)

@[simp] lemma string_zero (v0 : V) : string v0 0 = v0 := rfl
@[simp] lemma string_succ (v0 : V) (n : ℕ) : string v0 (n + 1) = F (string v0 n) := rfl

lemma string_H (v0 : V) (lam : ℕ) (hH : H v0 = (lam : ℚ) • v0) :
    ∀ n, H (string v0 n) = ((lam : ℚ) - 2 * (n : ℚ)) • string v0 n := by
  intro n
  induction n with
  | zero => simpa using hH
  | succ n ih =>
    rw [string_succ, H_on_F, ih, map_smul, ← sub_smul]
    congr 1
    push_cast
    ring

lemma string_E (v0 : V) (lam : ℕ) (hE : E v0 = 0) (hH : H v0 = (lam : ℚ) • v0) :
    ∀ n, E (string v0 (n + 1)) =
      ((n + 1 : ℚ) * ((lam : ℚ) - (n : ℚ))) • string v0 n := by
  intro n
  induction n with
  | zero =>
    simp only [string_succ, string_zero, E_on_F, hE, map_zero, zero_add, hH]
    congr 1
    simp
  | succ n ih =>
    rw [string_succ, E_on_F, ih, string_H v0 lam hH (n + 1), map_smul, string_succ, ← add_smul]
    congr 1
    push_cast
    ring

lemma string_ne (v0 : V) (lam : ℕ) (hE : E v0 = 0) (hH : H v0 = (lam : ℚ) • v0)
    (hv : v0 ≠ 0) : ∀ n, n ≤ lam → string v0 n ≠ 0 := by
  intro n hn
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    intro hzero
    have hn' : n ≤ lam := Nat.le_trans (Nat.le_succ n) hn
    have hlt : (n : ℚ) < lam := by exact_mod_cast (Nat.lt_of_succ_le hn)
    have hcoeff : ((n + 1 : ℚ) * ((lam : ℚ) - (n : ℚ))) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) (sub_ne_zero.mpr (ne_of_gt hlt))
    have hEeq := string_E v0 lam hE hH n
    rw [hzero, map_zero] at hEeq
    exact ih hn' ((smul_eq_zero.mp hEeq.symm).resolve_left hcoeff)

lemma support_of_eigen (w : V) {μ : ℚ} (hw : H w = μ • w) (k : Fin 17) (a : Fin 3)
    (hμ : (18 : ℚ) - 2 * (((k : ℕ) + (a : ℕ) : ℕ) : ℚ) ≠ μ) : w (k, a) = 0 := by
  have hpt := congr_fun hw (k, a)
  rw [H_coord, Pi.smul_apply, rat_smul] at hpt
  have hdiff : ((18 : ℚ) - 2 * ((((k : ℕ) + (a : ℕ) : ℕ) : ℚ)) - μ) * w (k, a) = 0 := by
    rw [sub_mul, hpt, sub_self]
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hμ
  · exact h0

lemma weight_ne_of_sum_ne {k : Fin 17} {a : Fin 3} {s : ℕ}
    (hs : (k : ℕ) + (a : ℕ) ≠ s) :
    (18 : ℚ) - 2 * ((((k : ℕ) + (a : ℕ) : ℕ) : ℚ)) ≠ (18 : ℚ) - 2 * (s : ℚ) := by
  intro h
  apply hs
  have : (((k : ℕ) + (a : ℕ) : ℕ) : ℚ) = s := by linarith
  exact_mod_cast this

lemma eq_zero_of_weight (w : V) (s : ℕ) (hw : H w = ((18 : ℚ) - 2 * (s : ℚ)) • w)
    (hs : ∀ k : Fin 17, ∀ a : Fin 3, (k : ℕ) + (a : ℕ) ≠ s) : w = 0 := by
  ext ⟨k, a⟩
  exact support_of_eigen w hw k a (weight_ne_of_sum_ne (hs k a))

lemma string_vanish9 : string v9 19 = 0 := by
  apply eq_zero_of_weight _ 19
  · simpa using string_H v9 18 H_v9 19
  · intro k a hsum
    have hk : (k : ℕ) ≤ 16 := by have := k.isLt; omega
    have ha : (a : ℕ) ≤ 2 := by have := a.isLt; omega
    omega

lemma E_kills_weight_neg18 (w : V) (hw : H w = (-18 : ℚ) • w) (hE : E w = 0) : w = 0 := by
  have hsup : ∀ (k : Fin 17) (a : Fin 3), (k : ℕ) + (a : ℕ) ≠ 18 → w (k, a) = 0 := by
    intro k a hs
    have hμ : (18 : ℚ) - 2 * (18 : ℚ) = -18 := by norm_num
    rw [← hμ] at hw
    exact support_of_eigen w hw k a (weight_ne_of_sum_ne hs)
  ext ⟨k, a⟩
  by_cases hka : k = 16 ∧ a = 2
  · rcases hka with ⟨rfl, rfl⟩
    have hEc := congr_fun hE ((16 : Fin 17), (1 : Fin 3))
    rw [E_coord] at hEc
    have hnot : ¬ ((16 : Fin 17) : ℕ) + 1 < 17 := by decide
    have hyes : ((1 : Fin 3) : ℕ) + 1 < 3 := by decide
    rw [dif_neg hnot, dif_pos hyes, zero_add] at hEc
    have ha2 : (⟨((1 : Fin 3) : ℕ) + 1, hyes⟩ : Fin 3) = 2 := by
      apply Fin.ext
      simp only [Fin.val_mk]
      norm_num
    rw [ha2] at hEc
    exact (mul_eq_zero.mp hEc).resolve_left (by norm_num)
  · by_cases hsum : (k : ℕ) + (a : ℕ) = 18
    · have hk : (k : ℕ) ≤ 16 := by have := k.isLt; omega
      have ha : (a : ℕ) ≤ 2 := by have := a.isLt; omega
      have : k = 16 ∧ a = 2 := by
        have hk16 : (k : ℕ) = 16 := by omega
        have ha2 : (a : ℕ) = 2 := by omega
        exact ⟨Fin.ext hk16, Fin.ext ha2⟩
      exact absurd this hka
    · exact hsup k a hsum

lemma string_vanish8 : string v8 17 = 0 := by
  apply E_kills_weight_neg18
  · have h := string_H v8 16 H_v8 17
    have hμ : ((16 : ℚ) - 2 * (17 : ℚ)) = -18 := by norm_num
    simpa [hμ] using h
  · have h := string_E v8 16 E_v8 H_v8 16
    have hμ : ((16 : ℚ) + 1) * ((16 : ℚ) - 16) = 0 := by norm_num
    simpa [hμ] using h

lemma E_kills_weight_neg16 (w : V) (hw : H w = (-16 : ℚ) • w) (hE : E w = 0) : w = 0 := by
  have hsup : ∀ (k : Fin 17) (a : Fin 3), (k : ℕ) + (a : ℕ) ≠ 17 → w (k, a) = 0 := by
    intro k a hs
    have hμ : (18 : ℚ) - 2 * (17 : ℚ) = -16 := by norm_num
    rw [← hμ] at hw
    exact support_of_eigen w hw k a (weight_ne_of_sum_ne hs)
  ext ⟨k, a⟩
  by_cases h152 : k = 15 ∧ a = 2
  · rcases h152 with ⟨rfl, rfl⟩
    have hEc := congr_fun hE ((14 : Fin 17), (2 : Fin 3))
    rw [E_coord] at hEc
    have hyes : ((14 : Fin 17) : ℕ) + 1 < 17 := by decide
    have hnot : ¬ ((2 : Fin 3) : ℕ) + 1 < 3 := by decide
    rw [dif_pos hyes, dif_neg hnot, add_zero] at hEc
    have hk' : (⟨((14 : Fin 17) : ℕ) + 1, hyes⟩ : Fin 17) = 15 := by
      apply Fin.ext
      simp only [Fin.val_mk]
      norm_num
    rw [hk'] at hEc
    exact (mul_eq_zero.mp hEc).resolve_left (by norm_num)
  · by_cases h161 : k = 16 ∧ a = 1
    · rcases h161 with ⟨rfl, rfl⟩
      have hEc := congr_fun hE ((16 : Fin 17), (0 : Fin 3))
      rw [E_coord] at hEc
      have hnot : ¬ ((16 : Fin 17) : ℕ) + 1 < 17 := by decide
      have hyes : ((0 : Fin 3) : ℕ) + 1 < 3 := by decide
      rw [dif_neg hnot, dif_pos hyes, zero_add] at hEc
      have ha' : (⟨((0 : Fin 3) : ℕ) + 1, hyes⟩ : Fin 3) = 1 := by
        apply Fin.ext
        simp only [Fin.val_mk]
        norm_num
      rw [ha'] at hEc
      exact (mul_eq_zero.mp hEc).resolve_left (by norm_num)
    · by_cases hsum : (k : ℕ) + (a : ℕ) = 17
      · have hk : (k : ℕ) ≤ 16 := by have := k.isLt; omega
        have ha : (a : ℕ) ≤ 2 := by have := a.isLt; omega
        have : (k = 15 ∧ a = 2) ∨ (k = 16 ∧ a = 1) := by
          have hcases : (k : ℕ) = 15 ∧ (a : ℕ) = 2 ∨ (k : ℕ) = 16 ∧ (a : ℕ) = 1 := by omega
          rcases hcases with ⟨hk', ha'⟩ | ⟨hk', ha'⟩
          · exact Or.inl ⟨Fin.ext hk', Fin.ext ha'⟩
          · exact Or.inr ⟨Fin.ext hk', Fin.ext ha'⟩
        rcases this with h | h
        · exact absurd h h152
        · exact absurd h h161
      · exact hsup k a hsum

lemma string_vanish7 : string v7 15 = 0 := by
  apply E_kills_weight_neg16
  · have h := string_H v7 14 H_v7 15
    have hμ : ((14 : ℚ) - 2 * (15 : ℚ)) = -16 := by norm_num
    simpa [hμ] using h
  · have h := string_E v7 14 E_v7 H_v7 14
    have hμ : ((14 : ℚ) + 1) * ((14 : ℚ) - 14) = 0 := by norm_num
    simpa [hμ] using h

/-! ## The three submodules -/

def hwSpan (v0 : V) (lam : ℕ) : Submodule ℚ V :=
  span ℚ (Set.range fun t : Fin (lam + 1) => string v0 (t : ℕ))

def spin7 : Submodule ℚ V := hwSpan v7 14
def spin8 : Submodule ℚ V := hwSpan v8 16
def spin9 : Submodule ℚ V := hwSpan v9 18
def compl : Submodule ℚ V := spin8 ⊔ spin9

lemma string_mem (v0 : V) (lam : ℕ) (t : Fin (lam + 1)) :
    string v0 (t : ℕ) ∈ hwSpan v0 lam :=
  subset_span ⟨t, rfl⟩

lemma maps_hwSpan_E (v0 : V) (lam : ℕ) (hE : E v0 = 0) (hH : H v0 = (lam : ℚ) • v0) :
    ∀ x ∈ hwSpan v0 lam, E x ∈ hwSpan v0 lam := by
  have hgen : ∀ m ∈ Set.range fun t : Fin (lam + 1) => string v0 (t : ℕ),
      E m ∈ hwSpan v0 lam := by
    rintro _ ⟨t, rfl⟩
    by_cases ht : (t : ℕ) = 0
    · change E (string v0 (t : ℕ)) ∈ hwSpan v0 lam
      rw [ht, string_zero, hE]
      exact zero_mem _
    · have hpos : 0 < (t : ℕ) := Nat.pos_of_ne_zero ht
      have hpred : (t : ℕ) = (t : ℕ) - 1 + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
      have hsm := string_E v0 lam hE hH ((t : ℕ) - 1)
      rw [← hpred] at hsm
      rw [hsm]
      exact smul_mem _ _ (string_mem v0 lam ⟨(t : ℕ) - 1, by have := t.isLt; omega⟩)
  intro x hx
  have hle : map E (hwSpan v0 lam) ≤ hwSpan v0 lam := by
    rw [hwSpan, Submodule.map_span_le]
    exact hgen
  exact hle (mem_map_of_mem hx)

lemma maps_hwSpan_H (v0 : V) (lam : ℕ) (hH : H v0 = (lam : ℚ) • v0) :
    ∀ x ∈ hwSpan v0 lam, H x ∈ hwSpan v0 lam := by
  have hgen : ∀ m ∈ Set.range fun t : Fin (lam + 1) => string v0 (t : ℕ),
      H m ∈ hwSpan v0 lam := by
    rintro _ ⟨t, rfl⟩
    rw [string_H v0 lam hH]
    exact smul_mem _ _ (string_mem v0 lam t)
  intro x hx
  have hle : map H (hwSpan v0 lam) ≤ hwSpan v0 lam := by
    rw [hwSpan, Submodule.map_span_le]
    exact hgen
  exact hle (mem_map_of_mem hx)

lemma maps_hwSpan_F (v0 : V) (lam : ℕ) (hvan : string v0 (lam + 1) = 0) :
    ∀ x ∈ hwSpan v0 lam, F x ∈ hwSpan v0 lam := by
  have hgen : ∀ m ∈ Set.range fun t : Fin (lam + 1) => string v0 (t : ℕ),
      F m ∈ hwSpan v0 lam := by
    rintro _ ⟨t, rfl⟩
    by_cases ht : (t : ℕ) = lam
    · rw [show F (string v0 (t : ℕ)) = string v0 (lam + 1) by rw [ht, ← string_succ], hvan]
      exact zero_mem _
    · exact string_mem v0 lam ⟨(t : ℕ) + 1, by have := t.isLt; omega⟩
  intro x hx
  have hle : map F (hwSpan v0 lam) ≤ hwSpan v0 lam := by
    rw [hwSpan, Submodule.map_span_le]
    exact hgen
  exact hle (mem_map_of_mem hx)

lemma F_spin8 (x : V) (hx : x ∈ spin8) : F x ∈ spin8 :=
  maps_hwSpan_F v8 16 string_vanish8 x hx

lemma H_spin7 (x : V) (hx : x ∈ spin7) : H x ∈ spin7 :=
  maps_hwSpan_H v7 14 H_v7 x hx

lemma E_spin7 (x : V) (hx : x ∈ spin7) : E x ∈ spin7 :=
  maps_hwSpan_E v7 14 E_v7 H_v7 x hx

lemma F_spin7 (x : V) (hx : x ∈ spin7) : F x ∈ spin7 :=
  maps_hwSpan_F v7 14 string_vanish7 x hx

/-! ## The error at the top of the spin-7 string lies in the spin-8 string. -/

lemma apply_errE : applyFrameE v7 - kappaSpin7 • applyE v7 = (2 : ℚ) • v8 := by
  ext ⟨k, a⟩
  fin_cases k <;> fin_cases a <;>
    simp [applyFrameE, applyE, rightRaise, leftRaise, raise, v7, v8, eVec, kappaSpin7,
      Pi.sub_apply, Pi.smul_apply, rat_smul] <;> norm_num

lemma apply_errH : applyFrameH v7 - kappaSpin7 • applyH v7 = (-1 / 4 : ℚ) • applyF v8 := by
  ext ⟨k, a⟩
  fin_cases k <;> fin_cases a <;>
    simp [applyFrameH, applyH, applyF, rightWeight, leftWeight, leftLower, rightLower, weight,
      lower, v7, v8, eVec, kappaSpin7, Pi.sub_apply, Pi.smul_apply, rat_smul] <;> norm_num

lemma apply_errF :
    applyFrameF v7 - kappaSpin7 • applyF v7 = (-1 / 120 : ℚ) • applyF (applyF v8) := by
  ext ⟨k, a⟩
  fin_cases k <;> fin_cases a <;>
    simp [applyFrameF, applyF, rightLower, leftLower, lower, v7, v8, eVec, kappaSpin7,
      Pi.sub_apply, Pi.smul_apply, rat_smul] <;> norm_num

lemma errE_v7 : (frameE - kappaSpin7 • E) v7 = (2 : ℚ) • v8 := by
  simpa using apply_errE

lemma errH_v7 : (frameH - kappaSpin7 • H) v7 = (-1 / 4 : ℚ) • F v8 := by
  simpa using apply_errH

lemma errF_v7 : (frameF - kappaSpin7 • F) v7 = (-1 / 120 : ℚ) • F (F v8) := by
  simpa using apply_errF

lemma errE_step (u : V) :
    (frameE - kappaSpin7 • E) (F u) =
      F ((frameE - kappaSpin7 • E) u) + (frameH - kappaSpin7 • H) u := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, frameE_on_F, E_on_F, smul_add]
  rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply]
  module

lemma errF_step (u : V) :
    (frameF - kappaSpin7 • F) (F u) = F ((frameF - kappaSpin7 • F) u) := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, frameF_on_F, LinearMap.sub_apply,
    LinearMap.smul_apply, map_sub, map_smul]

lemma errH_step (u : V) :
    (frameH - kappaSpin7 • H) (F u) =
      F ((frameH - kappaSpin7 • H) u) - (2 : ℚ) • (frameF - kappaSpin7 • F) u := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, frameH_on_F, H_on_F, smul_sub, smul_smul]
  rw [LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_smul]
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_sub, smul_smul]
  rw [show kappaSpin7 * 2 = 2 * kappaSpin7 by ring]
  module

lemma err_string : ∀ n, n ≤ 14 →
    (frameE - kappaSpin7 • E) (string v7 n) ∈ spin8 ∧
    (frameF - kappaSpin7 • F) (string v7 n) ∈ spin8 ∧
    (frameH - kappaSpin7 • H) (string v7 n) ∈ spin8 := by
  intro n hn
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [string_zero, errE_v7]
      exact smul_mem _ _ (string_mem v8 16 ⟨0, by decide⟩)
    · rw [string_zero, errF_v7]
      have hstr : F (F v8) = string v8 2 := by
        rw [show F v8 = string v8 1 by rw [string_succ, string_zero], ← string_succ]
      rw [hstr]
      exact smul_mem _ _ (string_mem v8 16 ⟨2, by decide⟩)
    · rw [string_zero, errH_v7]
      have hstr : F v8 = string v8 1 := by rw [string_succ, string_zero]
      rw [hstr]
      exact smul_mem _ _ (string_mem v8 16 ⟨1, by decide⟩)
  | succ n ih =>
    obtain ⟨iE, iF, iH⟩ := ih (Nat.le_trans (Nat.le_succ _) hn)
    refine ⟨?_, ?_, ?_⟩
    · rw [string_succ, errE_step]
      exact add_mem (F_spin8 _ iE) iH
    · rw [string_succ, errF_step]
      exact F_spin8 _ iF
    · rw [string_succ, errH_step]
      exact sub_mem (F_spin8 _ iH) (smul_mem _ _ iF)

lemma err_on_generators (t : Fin 15) :
    (frameE - kappaSpin7 • E) (string v7 (t : ℕ)) ∈ spin8 ∧
    (frameF - kappaSpin7 • F) (string v7 (t : ℕ)) ∈ spin8 ∧
    (frameH - kappaSpin7 • H) (string v7 (t : ℕ)) ∈ spin8 :=
  err_string (t : ℕ) (Nat.le_of_lt_succ t.isLt)

lemma errE_mem (v : V) (hv : v ∈ spin7) : (frameE - kappaSpin7 • E) v ∈ spin8 := by
  have hgen : ∀ m ∈ Set.range fun t : Fin 15 => string v7 (t : ℕ),
      (frameE - kappaSpin7 • E) m ∈ spin8 := by
    rintro _ ⟨t, rfl⟩
    exact (err_on_generators t).1
  have hle : map (frameE - kappaSpin7 • E) spin7 ≤ spin8 := by
    rw [spin7, hwSpan, Submodule.map_span_le]
    exact hgen
  exact hle (mem_map_of_mem hv)

lemma errF_mem (v : V) (hv : v ∈ spin7) : (frameF - kappaSpin7 • F) v ∈ spin8 := by
  have hgen : ∀ m ∈ Set.range fun t : Fin 15 => string v7 (t : ℕ),
      (frameF - kappaSpin7 • F) m ∈ spin8 := by
    rintro _ ⟨t, rfl⟩
    exact (err_on_generators t).2.1
  have hle : map (frameF - kappaSpin7 • F) spin7 ≤ spin8 := by
    rw [spin7, hwSpan, Submodule.map_span_le]
    exact hgen
  exact hle (mem_map_of_mem hv)

lemma errH_mem (v : V) (hv : v ∈ spin7) : (frameH - kappaSpin7 • H) v ∈ spin8 := by
  have hgen : ∀ m ∈ Set.range fun t : Fin 15 => string v7 (t : ℕ),
      (frameH - kappaSpin7 • H) m ∈ spin8 := by
    rintro _ ⟨t, rfl⟩
    exact (err_on_generators t).2.2
  have hle : map (frameH - kappaSpin7 • H) spin7 ≤ spin8 := by
    rw [spin7, hwSpan, Submodule.map_span_le]
    exact hgen
  exact hle (mem_map_of_mem hv)

theorem frame_sub_kappa_mem_spin8 (v : V) (hv : v ∈ spin7) :
    (frameE - kappaSpin7 • E) v ∈ spin8 ∧
    (frameF - kappaSpin7 • F) v ∈ spin8 ∧
    (frameH - kappaSpin7 • H) v ∈ spin8 :=
  ⟨errE_mem v hv, errF_mem v hv, errH_mem v hv⟩

theorem frame_sub_kappa_mem_compl (v : V) (hv : v ∈ spin7) :
    (frameE - kappaSpin7 • E) v ∈ compl ∧
    (frameF - kappaSpin7 • F) v ∈ compl ∧
    (frameH - kappaSpin7 • H) v ∈ compl := by
  obtain ⟨hE, hF, hH⟩ := frame_sub_kappa_mem_spin8 v hv
  exact ⟨mem_sup_left hE, mem_sup_left hF, mem_sup_left hH⟩

/-! ## Casimir, dimension, complement -/

def applyCasimir (v : V) : V :=
  (1 / 4 : ℚ) • applyH (applyH v) + (1 / 2 : ℚ) • (applyE (applyF v) + applyF (applyE v))

lemma casimir_F_point (v : V) (k : Fin 17) (a : Fin 3) :
    applyCasimir (applyF v) (k, a) = applyF (applyCasimir v) (k, a) := by
  fin_cases k <;> fin_cases a <;>
    simp [applyCasimir, applyF, applyH, applyE, leftLower, rightLower, leftWeight, rightWeight,
      leftRaise, rightRaise, lower, raise, weight, Pi.smul_apply, Pi.add_apply, rat_smul] <;> ring

def casimir : V →ₗ[ℚ] V where
  toFun := applyCasimir
  map_add' v w := by
    have hHH : applyH (applyH (v + w)) = applyH (applyH v) + applyH (applyH w) := by
      rw [← H_apply, ← H_apply, map_add, map_add]
      simp [H_apply]
    have hEF : applyE (applyF (v + w)) = applyE (applyF v) + applyE (applyF w) := by
      rw [← E_apply, ← F_apply, map_add, map_add]
      simp [E_apply, F_apply]
    have hFE : applyF (applyE (v + w)) = applyF (applyE v) + applyF (applyE w) := by
      rw [← F_apply, ← E_apply, map_add, map_add]
      simp [E_apply, F_apply]
    ext p
    simp only [applyCasimir, Pi.add_apply, Pi.smul_apply, rat_smul, hHH, hEF, hFE]
    ring
  map_smul' c v := by
    have hHH : applyH (applyH (c • v)) = c • applyH (applyH v) := by
      rw [← H_apply, ← H_apply, map_smul, map_smul]
      simp [H_apply]
    have hEF : applyE (applyF (c • v)) = c • applyE (applyF v) := by
      rw [← E_apply, ← F_apply, map_smul, map_smul]
      simp [E_apply, F_apply]
    have hFE : applyF (applyE (c • v)) = c • applyF (applyE v) := by
      rw [← F_apply, ← E_apply, map_smul, map_smul]
      simp [E_apply, F_apply]
    ext p
    simp only [applyCasimir, hHH, hEF, hFE, smul_add, smul_smul, Pi.add_apply, Pi.smul_apply,
      rat_smul, RingHom.id_apply]
    ring

@[simp] lemma casimir_apply (v : V) : casimir v = applyCasimir v := rfl

lemma casimir_F_apply (v : V) : casimir (F v) = F (casimir v) := by
  ext ⟨k, a⟩
  simp only [casimir_apply, F_apply]
  exact casimir_F_point v k a

lemma casimir_hw (v0 : V) (lam : ℕ) (hE : E v0 = 0) (hH : H v0 = (lam : ℚ) • v0) :
    casimir v0 = ((lam : ℚ) / 2 * ((lam : ℚ) / 2 + 1)) • v0 := by
  have hEF : E (F v0) = (lam : ℚ) • v0 := by rw [E_on_F, hE, map_zero, zero_add, hH]
  have hHH : H (H v0) = ((lam : ℚ) * (lam : ℚ)) • v0 := by
    rw [hH, map_smul, hH, smul_smul]
  have hFE : F (E v0) = 0 := by rw [hE, map_zero]
  rw [casimir_apply, applyCasimir,
    show applyH (applyH v0) = H (H v0) by simp [H_apply],
    show applyE (applyF v0) = E (F v0) by simp [E_apply, F_apply],
    show applyF (applyE v0) = F (E v0) by simp [F_apply, E_apply],
    hHH, hEF, hFE, add_zero, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

lemma casimir_string (v0 : V) (lam : ℕ) (hE : E v0 = 0) (hH : H v0 = (lam : ℚ) • v0) :
    ∀ n, casimir (string v0 n) =
      ((lam : ℚ) / 2 * ((lam : ℚ) / 2 + 1)) • string v0 n := by
  intro n
  induction n with
  | zero => simpa using casimir_hw v0 lam hE hH
  | succ n ih =>
    rw [string_succ, casimir_F_apply, ih, map_smul]

lemma casimir_on_span (v0 : V) (lam : ℕ) (μ : ℚ)
    (hstring : ∀ t : Fin (lam + 1), casimir (string v0 (t : ℕ)) = μ • string v0 (t : ℕ))
    (x : V) (hx : x ∈ hwSpan v0 lam) : casimir x = μ • x := by
  have hsub : Set.range (fun t : Fin (lam + 1) => string v0 (t : ℕ)) ⊆
      Module.End.eigenspace casimir μ := by
    rintro _ ⟨t, rfl⟩
    exact (Module.End.mem_eigenspace_iff).2 (hstring t)
  have hle : hwSpan v0 lam ≤ Module.End.eigenspace casimir μ := by
    rw [hwSpan, span_le]
    exact hsub
  exact (Module.End.mem_eigenspace_iff).1 (hle hx)

lemma mu7 : ((14 : ℚ) / 2 * ((14 : ℚ) / 2 + 1)) = 56 := by norm_num
lemma mu8 : ((16 : ℚ) / 2 * ((16 : ℚ) / 2 + 1)) = 72 := by norm_num
lemma mu9 : ((18 : ℚ) / 2 * ((18 : ℚ) / 2 + 1)) = 90 := by norm_num

lemma casimir_spin7 (x : V) (hx : x ∈ spin7) : casimir x = (56 : ℚ) • x := by
  apply casimir_on_span v7 14 56 ?_ x hx
  intro t
  rw [casimir_string v7 14 E_v7 H_v7]
  congr 1
  norm_num

lemma casimir_spin8 (x : V) (hx : x ∈ spin8) : casimir x = (72 : ℚ) • x := by
  apply casimir_on_span v8 16 72 ?_ x hx
  intro t
  rw [casimir_string v8 16 E_v8 H_v8]
  congr 1
  norm_num

lemma casimir_spin9 (x : V) (hx : x ∈ spin9) : casimir x = (90 : ℚ) • x := by
  apply casimir_on_span v9 18 90 ?_ x hx
  intro t
  rw [casimir_string v9 18 E_v9 H_v9]
  congr 1
  norm_num

lemma weight_inj (lam : ℕ) :
    Function.Injective (fun t : Fin (lam + 1) => (lam : ℚ) - 2 * ((t : ℕ) : ℚ)) := by
  intro t s h
  apply Fin.ext
  have : ((t : ℕ) : ℚ) = (s : ℕ) := by linarith
  exact_mod_cast this

lemma string_linInd (v0 : V) (lam : ℕ) (hE : E v0 = 0) (hH : H v0 = (lam : ℚ) • v0)
    (hv : v0 ≠ 0) :
    LinearIndependent ℚ (fun t : Fin (lam + 1) => string v0 (t : ℕ)) := by
  refine Module.End.eigenvectors_linearIndependent' H
    (fun t : Fin (lam + 1) => (lam : ℚ) - 2 * ((t : ℕ) : ℚ)) (weight_inj lam) _ ?_
  intro t
  rw [Module.End.hasEigenvector_iff]
  refine ⟨?_, string_ne v0 lam hE hH hv _ (Nat.le_of_lt_succ t.isLt)⟩
  rw [Module.End.mem_eigenspace_iff]
  simpa using string_H v0 lam hH (t : ℕ)

lemma finrank_hwSpan (v0 : V) (lam : ℕ) (hE : E v0 = 0) (hH : H v0 = (lam : ℚ) • v0)
    (hv : v0 ≠ 0) : finrank ℚ (hwSpan v0 lam) = lam + 1 := by
  rw [hwSpan, finrank_span_eq_card (string_linInd v0 lam hE hH hv)]
  simp

lemma finrank_spin7 : finrank ℚ spin7 = 15 := by
  rw [spin7, finrank_hwSpan v7 14 E_v7 H_v7 v7_ne]

lemma finrank_spin8 : finrank ℚ spin8 = 17 := by
  rw [spin8, finrank_hwSpan v8 16 E_v8 H_v8 v8_ne]

lemma finrank_spin9 : finrank ℚ spin9 = 19 := by
  rw [spin9, finrank_hwSpan v9 18 E_v9 H_v9 v9_ne]

lemma finrank_V : finrank ℚ V = 51 := by
  rw [Module.finrank_fintype_fun_eq_card]
  simp [Fintype.card_prod, Fintype.card_fin]

lemma disjoint_of_casimir {s t : Submodule ℚ V} {μ ν : ℚ}
    (hs : ∀ x ∈ s, casimir x = μ • x) (ht : ∀ x ∈ t, casimir x = ν • x) (hne : μ ≠ ν) :
    Disjoint s t := by
  rw [disjoint_iff, eq_bot_iff]
  intro x hx
  rw [mem_inf] at hx
  have h1 := hs x hx.1
  have h2 := ht x hx.2
  have hdiff : (μ - ν) • x = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
  rw [Submodule.mem_bot]
  exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

lemma disjoint_spin8_spin9 : Disjoint spin8 spin9 :=
  disjoint_of_casimir casimir_spin8 casimir_spin9 (by norm_num)

lemma disjoint_spin7_compl : Disjoint spin7 compl := by
  rw [disjoint_iff, eq_bot_iff]
  intro x hx
  rw [mem_inf] at hx
  rcases mem_sup.mp hx.2 with ⟨y, hy, z, hz, hxyz⟩
  have hΩx := casimir_spin7 x hx.1
  have hΩy := casimir_spin8 y hy
  have hΩz := casimir_spin9 z hz
  have hsum : (72 : ℚ) • y + (90 : ℚ) • z = (56 : ℚ) • y + (56 : ℚ) • z := by
    calc (72 : ℚ) • y + (90 : ℚ) • z
        = casimir y + casimir z := by rw [hΩy, hΩz]
      _ = casimir x := by rw [← map_add, hxyz]
      _ = (56 : ℚ) • x := hΩx
      _ = (56 : ℚ) • (y + z) := by rw [hxyz]
      _ = (56 : ℚ) • y + (56 : ℚ) • z := by rw [smul_add]
  have hre : (16 : ℚ) • y + (34 : ℚ) • z =
      ((72 : ℚ) • y + (90 : ℚ) • z) - ((56 : ℚ) • y + (56 : ℚ) • z) := by module
  have hlin : (16 : ℚ) • y + (34 : ℚ) • z = 0 := by rw [hre, sub_eq_zero.mpr hsum]
  have htwice : (2 : ℚ) • ((8 : ℚ) • y + (17 : ℚ) • z) = (16 : ℚ) • y + (34 : ℚ) • z := by
    module
  have h8 : (8 : ℚ) • y + (17 : ℚ) • z = 0 :=
    (smul_eq_zero.mp (htwice.trans hlin)).resolve_left (by norm_num)
  have h8y : (8 : ℚ) • y = -((17 : ℚ) • z) := (add_eq_zero_iff_eq_neg).mp h8
  have hyeq : y = (-(17 : ℚ) / 8) • z := by
    apply smul_right_injective (M := V) (r := (8 : ℚ)) (by norm_num)
    calc (8 : ℚ) • y = -((17 : ℚ) • z) := h8y
      _ = (-17 : ℚ) • z := by rw [neg_smul]
      _ = (8 * (-(17 : ℚ) / 8)) • z := by congr 1; ring
      _ = (8 : ℚ) • ((-(17 : ℚ) / 8) • z) := by rw [smul_smul]
  have hy0 : y = 0 := by
    have hy9 : y ∈ spin9 := by rw [hyeq]; exact smul_mem _ _ hz
    have hyinf : y ∈ spin8 ⊓ spin9 := ⟨hy, hy9⟩
    rw [disjoint_spin8_spin9.eq_bot, Submodule.mem_bot] at hyinf
    exact hyinf
  have hz0 : z = 0 := by
    have hzmul : (17 : ℚ) • z = 0 := by simpa [hy0] using h8
    exact (smul_eq_zero.mp hzmul).resolve_left (by norm_num)
  rw [Submodule.mem_bot, ← hxyz, hy0, hz0, add_zero]

lemma finrank_compl : finrank ℚ compl = 36 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq spin8 spin9
  rw [disjoint_spin8_spin9.eq_bot, finrank_bot, add_zero, finrank_spin8, finrank_spin9] at h
  rw [compl]
  exact h.trans (by norm_num)

/-- `V = U₇ ⊕ (U₈ ⊕ U₉)`. -/
theorem isCompl_spin7 : IsCompl spin7 compl := by
  refine (Submodule.isCompl_iff_disjoint spin7 compl ?_).2 disjoint_spin7_compl
  rw [finrank_V, finrank_spin7, finrank_compl]

noncomputable def spin7Proj : V →ₗ[ℚ] V :=
  spin7.projection compl isCompl_spin7

theorem kappaSpin7_ne_zero : kappaSpin7 ≠ 0 := by
  unfold kappaSpin7
  norm_num

theorem kappaSpin7_eq_kappa : (kappaSpin7 : ℝ) = S3ClosureGeneral.kappa 8 1 7 := by
  rw [S3ClosureGeneral.kappa_eight_one_seven]
  norm_num [kappaSpin7]

theorem projector_identity_of (sigmaOp Jop : V →ₗ[ℚ] V)
    (herr : ∀ v ∈ spin7, (sigmaOp - kappaSpin7 • Jop) v ∈ compl) :
    spin7Proj ∘ₗ sigmaOp ∘ₗ spin7Proj = kappaSpin7 • (spin7Proj ∘ₗ Jop ∘ₗ spin7Proj) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  have hu : spin7Proj v ∈ spin7 :=
    Submodule.projection_apply_mem isCompl_spin7 v
  have herru : (sigmaOp - kappaSpin7 • Jop) (spin7Proj v) ∈ compl := herr _ hu
  have hdec : sigmaOp (spin7Proj v) =
      kappaSpin7 • Jop (spin7Proj v) + (sigmaOp - kappaSpin7 • Jop) (spin7Proj v) := by
    rw [← add_sub_cancel (kappaSpin7 • Jop (spin7Proj v)) (sigmaOp (spin7Proj v))]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply]
  have hzero : spin7Proj ((sigmaOp - kappaSpin7 • Jop) (spin7Proj v)) = 0 :=
    Submodule.projection_apply_of_mem_right isCompl_spin7 herru
  rw [hdec, map_add, map_smul, hzero, add_zero]

/-- Chevalley form of `P Σᵢ P = κ P Jᵢ P` for spin 8 ⊗ spin 1 → spin 7, `κ = -1/8`. -/
theorem projector_identity :
    spin7Proj ∘ₗ frameE ∘ₗ spin7Proj = kappaSpin7 • (spin7Proj ∘ₗ E ∘ₗ spin7Proj) ∧
    spin7Proj ∘ₗ frameF ∘ₗ spin7Proj = kappaSpin7 • (spin7Proj ∘ₗ F ∘ₗ spin7Proj) ∧
    spin7Proj ∘ₗ frameH ∘ₗ spin7Proj = kappaSpin7 • (spin7Proj ∘ₗ H ∘ₗ spin7Proj) := by
  refine ⟨?_, ?_, ?_⟩
  · exact projector_identity_of frameE E fun v hv => (frame_sub_kappa_mem_compl v hv).1
  · exact projector_identity_of frameF F fun v hv => (frame_sub_kappa_mem_compl v hv).2.1
  · exact projector_identity_of frameH H fun v hv => (frame_sub_kappa_mem_compl v hv).2.2

/-- Algebraic half of `κ ≠ 0` towards `KillingPairing.cross`.

`B (J g) (Σ g) = κ * B (J g) (J g)` whenever `B` vanishes between the spin-7 submodule
and the complement, `J` preserves the submodule, and `Σ - κ J` lands in the complement.
Therefore `-c * B (J g) (Σ g) ≠ 0` when `c ≠ 0` and `B (J g) (J g) ≠ 0`.

The pairs `(frameE, E)`, `(frameF, F)` and `(frameH, H)` satisfy the hypotheses, by
`frame_sub_kappa_mem_compl`, `E_spin7`, `F_spin7` and `H_spin7`.

This does not prove `KillingPairing.cross`. The missing pieces are text §5.1
(`⟨[f, g], Eᵢ⟩ = -c ⟨f, Σᵢ g⟩` for divergence-free fields) and the identification of
record type `(8, 7)` with `spin7`, including a field `g` of that type with `J g ≠ 0`.
Neither is data of `S3RecordModel`. `KillingPairing.killing` is the frame bracket in the
Killing type and does not use `κ`. -/
theorem killingComponent_ne_zero
    (sigmaOp Jop : V →ₗ[ℚ] V)
    (herr : ∀ v ∈ spin7, (sigmaOp - kappaSpin7 • Jop) v ∈ compl)
    (hJ : ∀ v ∈ spin7, Jop v ∈ spin7)
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (hB : ∀ x ∈ spin7, ∀ y ∈ compl, B x y = 0)
    {c : ℚ} (hc : c ≠ 0)
    {g : V} (hg : g ∈ spin7)
    (hpos : B (Jop g) (Jop g) ≠ 0) :
    -c * B (Jop g) (sigmaOp g) ≠ 0 := by
  have hdec : sigmaOp g = kappaSpin7 • Jop g + (sigmaOp - kappaSpin7 • Jop) g := by
    rw [← add_sub_cancel (kappaSpin7 • Jop g) (sigmaOp g)]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply]
  have hpair : B (Jop g) (sigmaOp g) = kappaSpin7 * B (Jop g) (Jop g) := by
    rw [hdec, map_add, map_smul, hB _ (hJ g hg) _ (herr g hg), add_zero, rat_smul]
  rw [hpair]
  exact mul_ne_zero (neg_ne_zero.mpr hc) (mul_ne_zero kappaSpin7_ne_zero hpos)

end Unification.S3Kappa

#print axioms Unification.S3Kappa.projector_identity
#print axioms Unification.S3Kappa.isCompl_spin7
#print axioms Unification.S3Kappa.killingComponent_ne_zero
#print axioms Unification.S3Kappa.kappaSpin7_eq_kappa
#print axioms Unification.S3Kappa.frame_sub_kappa_mem_compl
