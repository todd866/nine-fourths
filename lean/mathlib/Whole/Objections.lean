import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Mathematical facts deciding structural questions on gauge invariance, scaling, polarisation, and triangle cancellation.

- Rung 1: Gauge equivalence of nonzero pair arrays (`ClockEquiv`) is determined by
  the diagonal entries and the triangle products through base part `0`, while
  individual off-diagonal entries are not gauge-invariant for `n ≥ 2`.
- Rung 2: Selection of `d = 3` and molecular viscosity `α = 1` by the Kolmogorov
  resolved-cell exponent `cellExp d α = d * 3 / (6 * α - 2) = 9 / 4`.
- Rung 3: Polarisation of `F x = B x x + L x` equals `B x y + B y x`, so the
  symmetric bilinear part (and its tensor, rank, and excess) does not depend on `L`.
- Rung 4: Closed-triangle sum of ohmic endpoint differences `X i j = u i - u j`,
  `Y j k = v j - v k`, `Z k i = w k - w i` expands into 8 products of single-index
  sums and cancels identically to `0`.
-/

namespace Whole

section Rung1

/-- Two pair arrays are clock-equivalent when related by a nonzero per-part rescaling `u`. -/
def ClockEquiv {n : ℕ} (X Y : Fin n → Fin n → ℂ) : Prop :=
  ∃ u : Fin n → ℂ, (∀ i, u i ≠ 0) ∧ ∀ i j, Y i j = u i * X i j / u j

theorem clockEquiv_symm {n : ℕ} {X Y : Fin n → Fin n → ℂ} (h : ClockEquiv X Y) :
    ClockEquiv Y X := by
  rcases h with ⟨u, hu, hXY⟩
  refine ⟨fun i => (u i)⁻¹, fun i => inv_ne_zero (hu i), fun i j => ?_⟩
  rw [hXY i j]
  have hui : u i ≠ 0 := hu i
  have huj : u j ≠ 0 := hu j
  field_simp

/-- Rung 1(a): For `n ≥ 1` and everywhere-nonzero complex pair arrays with matching
diagonals, clock equivalence holds iff all triangle products through part `0` agree. -/
theorem clockEquiv_iff_triangles {n : ℕ} (hn : 1 ≤ n) (X Y : Fin n → Fin n → ℂ)
    (hX : ∀ i j, X i j ≠ 0) (hY : ∀ i j, Y i j ≠ 0)
    (hdiag : ∀ i, X i i = Y i i) :
    ClockEquiv X Y ↔
      ∀ i j, X ⟨0, hn⟩ i * X i j * X j ⟨0, hn⟩ = Y ⟨0, hn⟩ i * Y i j * Y j ⟨0, hn⟩ := by
  let b : Fin n := ⟨0, hn⟩
  constructor
  · rintro ⟨u, hu, hXY⟩ i j
    change X b i * X i j * X j b = Y b i * Y i j * Y j b
    rw [hXY b i, hXY i j, hXY j b]
    have hub : u b ≠ 0 := hu b
    have hui : u i ≠ 0 := hu i
    have huj : u j ≠ 0 := hu j
    field_simp
  · intro htri
    refine ⟨fun i => X b i / Y b i, fun i => div_ne_zero (hX b i) (hY b i), fun i j => ?_⟩
    have hloop : X b j * X j b = Y b j * Y j b := by
      have hjj := htri j j
      rw [hdiag j] at hjj
      have h' : (X b j * X j b) * Y j j = (Y b j * Y j b) * Y j j := by
        calc
          (X b j * X j b) * Y j j = X b j * Y j j * X j b := by ring
          _ = Y b j * Y j j * Y j b := hjj
          _ = (Y b j * Y j b) * Y j j := by ring
      exact mul_right_cancel₀ (hY j j) h'
    have hmul : (Y i j * Y b i * X b j) * X j b = (X b i * X i j * Y b j) * X j b := by
      calc
        (Y i j * Y b i * X b j) * X j b = Y i j * Y b i * (X b j * X j b) := by ring
        _ = Y i j * Y b i * (Y b j * Y j b) := by rw [hloop]
        _ = (Y b i * Y i j * Y j b) * Y b j := by ring
        _ = (X b i * X i j * X j b) * Y b j := by rw [← htri i j]
        _ = (X b i * X i j * Y b j) * X j b := by ring
    have hcross : Y i j * Y b i * X b j = X b i * X i j * Y b j :=
      mul_right_cancel₀ (hX j b) hmul
    have hYbi : Y b i ≠ 0 := hY b i
    have hXbj : X b j ≠ 0 := hX b j
    have hYbj : Y b j ≠ 0 := hY b j
    field_simp
    exact hcross

/-- Rung 1(b): For `n ≥ 2` and any off-diagonal pair `i ≠ j`, the entry `X i j` is not
determined by the `ClockEquiv` class. -/
theorem clockEquiv_entry_not_invariant {n : ℕ} (_hn : 2 ≤ n) (X : Fin n → Fin n → ℂ)
    (hX : ∀ i j, X i j ≠ 0) {i j : Fin n} (hij : i ≠ j) :
    ∃ Y : Fin n → Fin n → ℂ, (∀ a b, Y a b ≠ 0) ∧ ClockEquiv Y X ∧ Y i j ≠ X i j := by
  let u : Fin n → ℂ := fun k => if k = i then (2 : ℂ) else 1
  have hu : ∀ k, u k ≠ 0 := by
    intro k
    dsimp [u]
    split_ifs <;> norm_num
  let Y : Fin n → Fin n → ℂ := fun a b => u a * X a b / u b
  have hY : ∀ a b, Y a b ≠ 0 := fun a b =>
    div_ne_zero (mul_ne_zero (hu a) (hX a b)) (hu b)
  have hXY : ClockEquiv X Y := ⟨u, hu, fun a b => rfl⟩
  refine ⟨Y, hY, clockEquiv_symm hXY, ?_⟩
  have hji : j ≠ i := hij.symm
  have hYij : Y i j = 2 * X i j := by
    simp [Y, u, hji]
  rw [hYij]
  intro heq
  have h0 : X i j = 0 := by
    have hsub := congrArg (· - X i j) heq
    simpa [two_mul] using hsub
  exact hX i j h0

end Rung1

section Rung2

/-- Side-length resolved-cell exponent `s = 3 / (6 * α - 2)` for damping order `α`. -/
def sideExp (α : ℚ) : ℚ :=
  3 / (6 * α - 2)

/-- Kolmogorov resolved-cell exponent in `d` spatial dimensions for damping order `α`. -/
def cellExp (d : ℕ) (α : ℚ) : ℚ :=
  (d : ℚ) * 3 / (6 * α - 2)

/-- Derivation step: the scale balance `(2 * α - 2 / 3) * s = 1` for `α > 1 / 3`
gives the side exponent `s = 3 / (6 * α - 2)`. -/
lemma sideExp_of_balance {α s : ℚ} (hα : (1 / 3 : ℚ) < α)
    (hbal : (2 * α - 2 / 3) * s = 1) : s = sideExp α := by
  have hden : (6 * α - 2 : ℚ) ≠ 0 := by linarith
  unfold sideExp
  field_simp [hden]
  linarith

/-- At molecular viscosity `α = 1`, the side exponent is `3 / 4`. -/
lemma sideExp_one : sideExp 1 = 3 / 4 := by
  norm_num [sideExp]

/-- In `d` dimensions, the cell exponent is `d` times the side exponent. -/
lemma cellExp_eq_mul_sideExp (d : ℕ) (α : ℚ) : cellExp d α = (d : ℚ) * sideExp α := by
  unfold cellExp sideExp
  ring

/-- Rung 2(a): With diffusive damping `α = 1`, `cellExp d 1 = 9 / 4` iff `d = 3`. -/
theorem cellExp_diffusive_iff (d : ℕ) : cellExp d 1 = 9 / 4 ↔ d = 3 := by
  unfold cellExp
  constructor
  · intro h
    have hd : (d : ℚ) = 3 := by linarith
    exact_mod_cast hd
  · rintro rfl
    norm_num

/-- Rung 2(b): In three dimensions (`d = 3`) with `α > 1 / 3`,
`cellExp 3 α = 9 / 4` iff `α = 1`. -/
theorem cellExp_threeD_iff {α : ℚ} (hα : (1 / 3 : ℚ) < α) : cellExp 3 α = 9 / 4 ↔ α = 1 := by
  have hden : (6 * α - 2 : ℚ) ≠ 0 := by linarith
  unfold cellExp
  constructor
  · intro h
    field_simp [hden] at h
    norm_num at h
    linarith
  · rintro rfl
    norm_num

/-- Rung 2(c): Explicit formulas for the two one-parameter families (`d = 3` and `α = 1`). -/
theorem cellExp_families (d : ℕ) (α : ℚ) :
    cellExp 3 α = 9 / (6 * α - 2) ∧ cellExp d 1 = (3 : ℚ) * d / 4 := by
  unfold cellExp
  constructor <;> ring

/-- Rung 2(c): Explicit counterexample witnesses showing neither `d = 3` nor `α = 1`
alone fixes the exponent to `9 / 4`. -/
theorem cellExp_counterexamples :
    cellExp 3 2 = 9 / 10 ∧ cellExp 2 1 = 3 / 2 := by
  unfold cellExp
  constructor <;> norm_num

end Rung2

section Rung3

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Quadratic-plus-linear map `F x = B x x + L x`. -/
def quadPlusLinear (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (L : V →ₗ[ℝ] V) (x : V) : V :=
  B x x + L x

/-- Polarisation `F (x + y) - F x - F y` of a map `F : V → V`. -/
def polarize (F : V → V) (x y : V) : V :=
  F (x + y) - F x - F y

/-- Rung 3: The polarisation of `F x = B x x + L x` equals `B x y + B y x` for all `x, y`. -/
theorem polarize_quadPlusLinear (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (L : V →ₗ[ℝ] V) (x y : V) :
    polarize (quadPlusLinear B L) x y = B x y + B y x := by
  simp only [polarize, quadPlusLinear, map_add, LinearMap.add_apply]
  abel

/-- The symmetric bilinear map `(x, y) ↦ (1 / 2) • (B x y + B y x)` associated with `B`. -/
noncomputable def symBilinear (B : V →ₗ[ℝ] V →ₗ[ℝ] V) : V →ₗ[ℝ] V →ₗ[ℝ] V where
  toFun x :=
    { toFun := fun y => (1 / 2 : ℝ) • (B x y + B y x)
      map_add' := fun y₁ y₂ => by
        simp only [map_add, LinearMap.add_apply]
        rw [← smul_add]
        congr 1
        abel
      map_smul' := fun c y => by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
        rw [← smul_add, smul_comm] }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
    rw [← smul_add]
    congr 1
    abel
  map_smul' c x := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, RingHom.id_apply]
    rw [← smul_add, smul_comm]

/-- The symmetric bilinear part of `F x = B x x + L x`, defined by half its polarisation. -/
noncomputable def symBilinearOfQuad (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (L : V →ₗ[ℝ] V) : V →ₗ[ℝ] V →ₗ[ℝ] V where
  toFun x :=
    { toFun := fun y => (1 / 2 : ℝ) • polarize (quadPlusLinear B L) x y
      map_add' := fun y₁ y₂ => by
        simp only [polarize_quadPlusLinear, map_add, LinearMap.add_apply]
        rw [← smul_add]
        congr 1
        abel
      map_smul' := fun c y => by
        simp only [polarize_quadPlusLinear, map_smul, LinearMap.smul_apply, RingHom.id_apply]
        rw [← smul_add, smul_comm] }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, polarize_quadPlusLinear, map_add,
      LinearMap.add_apply]
    rw [← smul_add]
    congr 1
    abel
  map_smul' c x := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, polarize_quadPlusLinear, map_smul,
      LinearMap.smul_apply, RingHom.id_apply]
    rw [← smul_add, smul_comm]

/-- The symmetric bilinear part of `B x x + L x` equals `symBilinear B`, independent of `L`. -/
theorem symBilinearOfQuad_eq (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (L : V →ₗ[ℝ] V) :
    symBilinearOfQuad B L = symBilinear B := by
  ext x y
  simp [symBilinearOfQuad, symBilinear, polarize_quadPlusLinear]

/-- Rung 3 conclusion: On a finite-dimensional real vector space `V`, the symmetric bilinear
part of `B x x + L x` does not depend on the linear map `L`. -/
theorem symBilinearOfQuad_indep_linear [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (L₁ L₂ : V →ₗ[ℝ] V) :
    symBilinearOfQuad B L₁ = symBilinearOfQuad B L₂ := by
  rw [symBilinearOfQuad_eq, symBilinearOfQuad_eq]

/-- Rung 3 conclusion: Consequently, the lifted tensor `V ⊗[ℝ] V →ₗ[ℝ] V` and every invariant
of the symmetric bilinear part (such as tensor rank and excess) do not depend on `L`. -/
theorem symTensor_indep_linear [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (L₁ L₂ : V →ₗ[ℝ] V) :
    TensorProduct.lift (symBilinearOfQuad B L₁) =
      TensorProduct.lift (symBilinearOfQuad B L₂) ∧
    ∀ {α : Type*} (inv : (V →ₗ[ℝ] V →ₗ[ℝ] V) → α),
      inv (symBilinearOfQuad B L₁) = inv (symBilinearOfQuad B L₂) := by
  rw [symBilinearOfQuad_indep_linear B L₁ L₂]
  exact ⟨rfl, fun _ => rfl⟩

end Rung3

section Rung4

/-- Helper: a triple sum of a separated product factors into the product of three single-index sums. -/
lemma triple_sum_factor {n : ℕ} (f g h : Fin n → ℚ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f i * g j * h k) =
      (∑ i : Fin n, f i) * (∑ j : Fin n, g j) * (∑ k : Fin n, h k) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- Rung 4: For ohmic endpoint differences `X i j = u i - u j`, `Y j k = v j - v k`,
`Z k i = w k - w i`, the closed-triangle sum expands into 8 products of single-index sums. -/
theorem ohmic_triangle_factor {n : ℕ} (u v w : Fin n → ℚ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (u i - u j) * (v j - v k) * (w k - w i)) =
      (∑ i : Fin n, u i) * (∑ j : Fin n, v j) * (∑ k : Fin n, w k)
      - (∑ i : Fin n, u i * w i) * (∑ j : Fin n, v j) * (∑ _k : Fin n, (1 : ℚ))
      - (∑ i : Fin n, u i) * (∑ _j : Fin n, (1 : ℚ)) * (∑ k : Fin n, v k * w k)
      + (∑ i : Fin n, u i * w i) * (∑ _j : Fin n, (1 : ℚ)) * (∑ k : Fin n, v k)
      - (∑ _i : Fin n, (1 : ℚ)) * (∑ j : Fin n, u j * v j) * (∑ k : Fin n, w k)
      + (∑ i : Fin n, w i) * (∑ j : Fin n, u j * v j) * (∑ _k : Fin n, (1 : ℚ))
      + (∑ _i : Fin n, (1 : ℚ)) * (∑ j : Fin n, u j) * (∑ k : Fin n, v k * w k)
      - (∑ i : Fin n, w i) * (∑ j : Fin n, u j) * (∑ k : Fin n, v k) := by
  have hexpand : ∀ i j k : Fin n,
      (u i - u j) * (v j - v k) * (w k - w i) =
        u i * v j * w k
        - (u i * w i) * v j * 1
        - u i * 1 * (v k * w k)
        + (u i * w i) * 1 * v k
        - 1 * (u j * v j) * w k
        + w i * (u j * v j) * 1
        + 1 * u j * (v k * w k)
        - w i * u j * v k := fun i j k => by ring
  simp only [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, triple_sum_factor]

/-- Rung 4 corollary: the 8 single-index products cancel in pairs, so the closed-triangle
sum of ohmic endpoint differences is identically zero. -/
theorem ohmic_triangle_sum_zero {n : ℕ} (u v w : Fin n → ℚ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (u i - u j) * (v j - v k) * (w k - w i)) = 0 := by
  rw [ohmic_triangle_factor]
  ring

end Rung4

end Whole
