import Unification.CubeFourier
import Mathlib.Analysis.Convex.Strict
import Mathlib.Data.Fintype.Option

/-
Adapted from google-research/symmetric-q-stability-lean (Apache License 2.0), files
`QStab/Fourier/HCAux.lean` and `QStab/Stage1/Compression.lean`; modified for Lean v4.36 and
this library's conventions.

# Induction on a binary cube

A cube with one more coordinate is two copies of the smaller cube, one for each value of the
new coordinate, so its functions are pairs. Relabelling the coordinates changes nothing.

**THEOREM**. Adding a coordinate gives the Cartesian product of `Bool` with the smaller cube
(`optCube`). On the cube with no coordinates, expectation evaluates a function at the unique
point and the noise operator is the identity (`E_of_isEmpty`, `T_of_isEmpty`). Any statement
about cubes that survives relabelling, holds for the empty cube and passes from a cube to the
cube with one more coordinate holds for every finite cube (`cube_induction`).

For the sections `h₊` and `h₋` at `true` and `false`, let `a = (h₊ + h₋)/2` be their half-sum
and `b = (h₊ − h₋)/2` their half-difference. Expectation averages the two section averages
(`E_option`). At new coordinate `c`, the noise operator gives `T_ρ a + ρ · sgn c · T_ρ b`
(`T_option`).

**THEOREM**. For a concave function on `[-1, 1]`, the symmetric sum of its values at `c ± w`
is nonincreasing as the spread `|w|` increases. When `|w₁| ≤ w₂` and `c ± w₂` lie in the
interval, the sum at `w₂` is at most the sum at `w₁` (`two_point_le`). For a strictly concave
function and `|w₁| < w₂`, the sum strictly decreases (`two_point_lt`).

## REPORT

**THEOREM**. Ported from `QStab/Fourier/HCAux.lean`: `ocons`, `ocons_none`, `ocons_some`,
`optCube`, `sum_cube_option`, `E_option`, `T_option`, `E_comp_equiv`, `T_comp_equiv`,
`E_of_isEmpty`, `T_of_isEmpty` and `cube_induction`. Ported from
`QStab/Stage1/Compression.lean`: `two_point_le` and `two_point_lt`, which the source places
in namespace `QStab.Compression` and which live here in `Unification.CubeInduction`.

Renames: none. `Finite.induction_empty_option` now takes its equivalence and `Fintype` arguments
implicitly; the proof of `cube_induction` is otherwise that of the source, with its three cases
in the same order. `E`, `T`, `kfac` and `sgn` are those of `Unification.CubeFourier`, which the
source had in the same namespace.

Not ported: the moment inequalities for `E` and the fourth and sixth moment bounds built on
them, the level bound, and the Rademacher moment combinatorics from the same source file, and
the compression construction that uses the two-point inequality. Nothing is weakened.
`cube_induction` is stated for predicates on finite index types in one universe, as in the
source. On `[-1, 1]`, `two_point_le` assumes concavity and `two_point_lt` assumes strict
concavity. Neither inequality requires a cube.
-/

namespace Unification.CubeInduction

open Unification.CubeFourier

open Finset

open scoped BigOperators

universe u v

noncomputable section

/-! ## Splitting off one coordinate -/

section Split

variable {α : Type u}

/-- Prepend a value `c` for the new coordinate `none` of `Option α`. -/
def ocons (c : Bool) (x : α → Bool) : Option α → Bool := fun o => Option.elim o c x

@[simp] lemma ocons_none (c : Bool) (x : α → Bool) : ocons c x none = c := rfl

@[simp] lemma ocons_some (c : Bool) (x : α → Bool) (i : α) : ocons c x (some i) = x i := rfl

/-- `(Option α → Bool) ≃ Bool × (α → Bool)`. -/
def optCube : (Option α → Bool) ≃ Bool × (α → Bool) where
  toFun y := (y none, fun i => y (some i))
  invFun p := ocons p.1 p.2
  left_inv y := by funext o; cases o <;> rfl
  right_inv _ := rfl

variable [Fintype α] [DecidableEq α]

/-- A sum over the larger cube is the sum over the two copies. -/
lemma sum_cube_option (F : (Option α → Bool) → ℝ) :
    ∑ y, F y = ∑ x, F (ocons true x) + ∑ x, F (ocons false x) := by
  rw [← Equiv.sum_comp (optCube (α := α)).symm F, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- Averaging over `Option α → Bool` = averaging over the new coordinate, then over `α → Bool`. -/
lemma E_option (F : (Option α → Bool) → ℝ) :
    E F = (E (fun x => F (ocons true x)) + E (fun x => F (ocons false x))) / 2 := by
  unfold E
  rw [sum_cube_option, Fintype.card_option, pow_succ]
  field_simp

/-- For the sections `h₊` at `true` and `h₋` at `false`, set `a = (h₊ + h₋)/2` and
`b = (h₊ − h₋)/2`. Then `T_ρ h (ocons c x) = T_ρ a x + ρ · sgn c · T_ρ b x`. -/
lemma T_option (ρ : ℝ) (h : (Option α → Bool) → ℝ) (c : Bool) (x : α → Bool) :
    T ρ h (ocons c x) = T ρ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x +
      ρ * sgn c * T ρ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x := by
  unfold T
  rw [sum_cube_option]
  simp only [Fintype.prod_option, ocons_none, ocons_some]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases c <;> simp [kfac, sgn] <;> ring

variable {β : Type v} [Fintype β] [DecidableEq β]

/-- Relabelling the coordinates does not change an expectation. -/
lemma E_comp_equiv (e : α ≃ β) (g : (β → Bool) → ℝ) :
    E (fun x : α → Bool => g (x ∘ e.symm)) = E g := by
  unfold E
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun x => rfl)

/-- Relabelling the coordinates commutes with the noise operator. -/
lemma T_comp_equiv (e : α ≃ β) (ρ : ℝ) (h : (β → Bool) → ℝ) (x : α → Bool) :
    T ρ (fun y : α → Bool => h (y ∘ e.symm)) x = T ρ h (x ∘ e.symm) := by
  unfold T
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun y => ?_)
  congr 1
  exact (Equiv.prod_comp e.symm (fun i => kfac ρ (x i) (y i))).symm

/-- The empty cube is one point: an expectation there is the value at that point. -/
lemma E_of_isEmpty [IsEmpty α] (g : (α → Bool) → ℝ) (x : α → Bool) : E g = g x := by
  unfold E
  rw [Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
  congr 1
  exact Subsingleton.elim _ _

/-- The empty cube is one point: the noise operator there is the identity. -/
lemma T_of_isEmpty [IsEmpty α] (ρ : ℝ) (h : (α → Bool) → ℝ) (x : α → Bool) : T ρ h x = h x := by
  unfold T
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1
  exact Subsingleton.elim _ _

end Split

/-- Induction over finite index types (with decidable equality), up to equivalence. -/
theorem cube_induction {P : ∀ (α : Type u) [Fintype α] [DecidableEq α], Prop}
    (of_equiv : ∀ (α β : Type u) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
      α ≃ β → P α → P β)
    (h_empty : ∀ (α : Type u) [Fintype α] [DecidableEq α] [IsEmpty α], P α)
    (h_option : ∀ (α : Type u) [Fintype α] [DecidableEq α], P α → P (Option α))
    (α : Type u) [Fintype α] [DecidableEq α] : P α := by
  have key : ∀ (γ : Type u) [Finite γ], ∀ [Fintype γ] [DecidableEq γ], P γ := by
    intro γ _
    refine Finite.induction_empty_option
      (P := fun γ => ∀ [Fintype γ] [DecidableEq γ], P γ) ?_ ?_ ?_ γ
    · intro α β e hα _ _
      let _ : Fintype α := Fintype.ofEquiv β e.symm
      let _ : DecidableEq α := Classical.decEq α
      exact of_equiv α β e hα
    · exact h_empty PEmpty
    · intro α _ hα _ _
      let _ : DecidableEq α := Classical.decEq α
      convert h_option α hα
  exact key α

/-! ## Concavity: the two-point inequality -/

/-- For `Ψ` concave on `[-1,1]`, `w ↦ Ψ(c + w) + Ψ(c - w)` is nonincreasing in `|w|` on
`[-(1 - |c|), 1 - |c|]`. -/
theorem two_point_le {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {c w₁ w₂ : ℝ}
    (hw : |w₁| ≤ w₂) (hp : c + w₂ ∈ Set.Icc (-1 : ℝ) 1) (hm : c - w₂ ∈ Set.Icc (-1 : ℝ) 1) :
    Ψ (c + w₂) + Ψ (c - w₂) ≤ Ψ (c + w₁) + Ψ (c - w₁) := by
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  rcases ((abs_nonneg w₁).trans hw).eq_or_lt with h0 | hpos
  · have h1 : w₁ = 0 := by linarith
    rw [h1, ← h0]
  · obtain ⟨t, ht⟩ : ∃ t, t = (w₂ + w₁) / (2 * w₂) := ⟨_, rfl⟩
    have hw₂ : w₂ ≠ 0 := ne_of_gt hpos
    have htw : t * (2 * w₂) = w₂ + w₁ := by rw [ht]; field_simp
    have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by rw [ht, sub_nonneg, div_le_one (by linarith)]; linarith
    have i₁ := hΨ.2 hp hm ht0 ht1 (by ring)
    have i₂ := hΨ.2 hm hp ht0 ht1 (by ring)
    have e₁ : t • (c + w₂) + (1 - t) • (c - w₂) = c + w₁ := by
      simp only [smul_eq_mul]; linear_combination htw
    have e₂ : t • (c - w₂) + (1 - t) • (c + w₂) = c - w₁ := by
      simp only [smul_eq_mul]; linear_combination -htw
    rw [e₁] at i₁
    rw [e₂] at i₂
    simp only [smul_eq_mul] at i₁ i₂
    linarith

/-- Strict version of `two_point_le` for strictly concave `Ψ` and `|w₁| < w₂`. -/
theorem two_point_lt {Ψ : ℝ → ℝ} (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {c w₁ w₂ : ℝ}
    (hw : |w₁| < w₂) (hp : c + w₂ ∈ Set.Icc (-1 : ℝ) 1) (hm : c - w₂ ∈ Set.Icc (-1 : ℝ) 1) :
    Ψ (c + w₂) + Ψ (c - w₂) < Ψ (c + w₁) + Ψ (c - w₁) := by
  obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
  have hpos : 0 < w₂ := (abs_nonneg w₁).trans_lt hw
  obtain ⟨t, ht⟩ : ∃ t, t = (w₂ + w₁) / (2 * w₂) := ⟨_, rfl⟩
  have hw₂ : w₂ ≠ 0 := ne_of_gt hpos
  have htw : t * (2 * w₂) = w₂ + w₁ := by rw [ht]; field_simp
  have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) (by linarith)
  have ht1 : 0 < 1 - t := by rw [ht, sub_pos, div_lt_one (by linarith)]; linarith
  have hne : c + w₂ ≠ c - w₂ := by intro h; linarith
  have i₁ := hΨ.2 hp hm hne ht0 ht1 (by ring)
  have i₂ := hΨ.2 hm hp hne.symm ht0 ht1 (by ring)
  have e₁ : t • (c + w₂) + (1 - t) • (c - w₂) = c + w₁ := by
    simp only [smul_eq_mul]; linear_combination htw
  have e₂ : t • (c - w₂) + (1 - t) • (c + w₂) = c - w₁ := by
    simp only [smul_eq_mul]; linear_combination -htw
  rw [e₁] at i₁
  rw [e₂] at i₂
  simp only [smul_eq_mul] at i₁ i₂
  linarith

end

end Unification.CubeInduction
