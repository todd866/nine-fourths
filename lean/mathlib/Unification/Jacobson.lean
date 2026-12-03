import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobson's Thermodynamic Derivation of Einstein's Equation (1995)

Pointwise and field-level formalization of Ted Jacobson,
"Thermodynamics of Spacetime: The Einstein Equation of State",
Phys. Rev. Lett. 75, 1260 (1995).

* **Part C1**: Null-cone characterization of symmetric bilinear forms in
  Minkowski signature `(-, +, …, +)` for dimension `d ≥ 3`.
  A symmetric matrix whose quadratic form vanishes on all null vectors is a
  unique scalar multiple of the Minkowski metric matrix `G`.
* **Part C2**: Pointwise local Rindler horizon thermodynamics (`HorizonGeometry`,
  `HorizonThermo`). From Unruh temperature `T_U = ħ κ / (2π)`, entropy density
  `dS = η δA`, heat flux `δQ`, Raychaudhuri focusing `δA`, and the Clausius
  relation `δQ = T_U η δA` for every null `k`, the boost parameter `κ` cancels
  and we obtain `∃! f, (2π / (ħ η c)) • T = R + f • G`.
* **Part C3**: Abstract divergence and contracted Bianchi identity over a
  connected spacetime region (`SpacetimeDiffGeom`, `SpacetimeHorizonField`).
  Energy-momentum conservation `div T = 0`, the contracted Bianchi identity
  `div R = (1/2) • d (tr_G R)`, metric compatibility `div (f • G) = d f`, and
  connectedness fix `f = -(1/2) tr_G R + Λ` for an integration constant `Λ`,
  yielding Einstein's equation
  `R - (1/2) (tr_G R) • G + Λ • G = (2π / (ħ η c)) • T`,
  with `2π / (ħ η) = 8π G_N` and `G_N = 1 / (4 ħ η)` in Jacobson's
  normalization (`c = 1`).
* **Part C4**: Converse direction and equivalence. If the Einstein equation
  holds with that coupling constant, the Clausius relation holds for every null
  vector `k` at every point, establishing `Clausius ⇔ Einstein` given the
  geometric fields.
-/

namespace Unification.Jacobson

open Matrix

/-! ### Setting: Minkowski metric, trace, and null vectors -/

/-- The Minkowski metric matrix `G = diag(-1, 1, …, 1)` in `d` dimensions. -/
def minkowskiMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i : Fin d => if i.val = 0 then (-1 : ℝ) else 1)

/-- The Minkowski bilinear form `g(x, y) = x ⬝ G y = -x₀ y₀ + ∑_{i ≥ 1} xᵢ yᵢ`. -/
def minkowskiForm {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  x ⬝ᵥ (minkowskiMatrix d *ᵥ y)

/-- The Minkowski metric trace `tr_G(A) = g^{ab} A_{ab} = tr(G A) = -A₀₀ + ∑_{i ≥ 1} Aᵢᵢ`.
Because `G² = I`, the inverse Minkowski matrix equals `G`. -/
def minkowskiTrace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (minkowskiMatrix d * A).trace

/-- A vector `k : Fin d → ℝ` is null (lightlike) if `g(k, k) = 0` and `k ≠ 0`. -/
def IsNull {d : ℕ} (k : Fin d → ℝ) : Prop :=
  minkowskiForm k k = 0 ∧ k ≠ 0

/-- Standard basis vector `eᵢ` in `Fin d → ℝ`. -/
def basisVec {d : ℕ} (i : Fin d) : Fin d → ℝ :=
  Pi.single i (1 : ℝ)

theorem minkowskiMatrix_isSymm (d : ℕ) : (minkowskiMatrix d).IsSymm :=
  Matrix.isSymm_diagonal _

theorem minkowskiMatrix_mul_self (d : ℕ) : minkowskiMatrix d * minkowskiMatrix d = 1 := by
  unfold minkowskiMatrix
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  split_ifs <;> norm_num

theorem minkowskiTrace_minkowskiMatrix (d : ℕ) :
    minkowskiTrace (minkowskiMatrix d) = (d : ℝ) := by
  unfold minkowskiTrace
  rw [minkowskiMatrix_mul_self, Matrix.trace_one, Fintype.card_fin]

theorem minkowskiForm_eq {d : ℕ} [NeZero d] (x y : Fin d → ℝ) :
    minkowskiForm x y =
      -(x 0 * y 0) + ∑ i ∈ Finset.univ.erase (0 : Fin d), x i * y i := by
  unfold minkowskiForm minkowskiMatrix
  simp only [dotProduct, Matrix.mulVec_diagonal]
  rw [← Finset.add_sum_erase Finset.univ
    (fun i : Fin d => x i * ((if i.val = 0 then (-1 : ℝ) else 1) * y i))
    (Finset.mem_univ (0 : Fin d))]
  have h0 : x 0 * ((if (0 : Fin d).val = 0 then (-1 : ℝ) else 1) * y 0) = -(x 0 * y 0) := by
    simp
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hval : i.val ≠ 0 := fun h => hne (Fin.ext h)
  simp [hval]

theorem minkowskiTrace_eq {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) :
    minkowskiTrace A = -(A 0 0) + ∑ i ∈ Finset.univ.erase (0 : Fin d), A i i := by
  unfold minkowskiTrace minkowskiMatrix
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [← Finset.add_sum_erase Finset.univ
    (fun i : Fin d => (if i.val = 0 then (-1 : ℝ) else 1) * A i i)
    (Finset.mem_univ (0 : Fin d))]
  have h0 : (if (0 : Fin d).val = 0 then (-1 : ℝ) else 1) * A 0 0 = -(A 0 0) := by
    simp
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hval : i.val ≠ 0 := fun h => hne (Fin.ext h)
  simp [hval]

/-! ### Quadratic form algebra for symmetric matrices -/

theorem basisVec_dotProduct_mulVec {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    basisVec i ⬝ᵥ (A *ᵥ basisVec j) = A i j := by
  simp [basisVec, dotProduct, mulVec, Pi.single_apply]

theorem symm_dotProduct_mulVec_comm {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hSymm : A.IsSymm) (u v : Fin d → ℝ) :
    v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  calc
    v ⬝ᵥ (A *ᵥ u) = (v ᵥ* A) ⬝ᵥ u := Matrix.dotProduct_mulVec v A u
    _ = (Aᵀ *ᵥ v) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
    _ = (A *ᵥ v) ⬝ᵥ u := by rw [hSymm.eq]
    _ = u ⬝ᵥ (A *ᵥ v) := dotProduct_comm _ _

theorem symm_quad_add {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hSymm : A.IsSymm) (u v : Fin d → ℝ) :
    (u + v) ⬝ᵥ (A *ᵥ (u + v)) =
      u ⬝ᵥ (A *ᵥ u) + 2 * (u ⬝ᵥ (A *ᵥ v)) + v ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    symm_dotProduct_mulVec_comm hSymm u v]
  ring

theorem symm_quad_smul {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u : Fin d → ℝ) :
    (c • u) ⬝ᵥ (A *ᵥ (c • u)) = c ^ 2 * (u ⬝ᵥ (A *ᵥ u)) := by
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem symm_quad_two {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hSymm : A.IsSymm)
    (a b : ℝ) (i j : Fin d) :
    (a • basisVec i + b • basisVec j) ⬝ᵥ (A *ᵥ (a • basisVec i + b • basisVec j)) =
      a ^ 2 * A i i + 2 * a * b * A i j + b ^ 2 * A j j := by
  rw [symm_quad_add hSymm, symm_quad_smul, symm_quad_smul,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    basisVec_dotProduct_mulVec, basisVec_dotProduct_mulVec, basisVec_dotProduct_mulVec]
  ring

theorem symm_quad_three {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hSymm : A.IsSymm)
    (a b c : ℝ) (p q r : Fin d) :
    (a • basisVec p + b • basisVec q + c • basisVec r) ⬝ᵥ
        (A *ᵥ (a • basisVec p + b • basisVec q + c • basisVec r)) =
      a ^ 2 * A p p + b ^ 2 * A q q + c ^ 2 * A r r +
        2 * a * b * A p q + 2 * a * c * A p r + 2 * b * c * A q r := by
  rw [symm_quad_add hSymm (a • basisVec p + b • basisVec q) (c • basisVec r),
    symm_quad_two hSymm a b p q, symm_quad_smul,
    Matrix.mulVec_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    basisVec_dotProduct_mulVec, basisVec_dotProduct_mulVec, basisVec_dotProduct_mulVec]
  ring

/-! ### Part C1: Null-cone characterization of symmetric forms -/

/-- Rational null vectors `e₀ ± eᵢ` for spatial index `i ≥ 1`. -/
theorem isNull_time_add_space {d : ℕ} (hd : 3 ≤ d)
    (i : Fin d) (hi : i.val ≠ 0) (s : ℝ) (hs : s ^ 2 = 1) :
    IsNull ((1 : ℝ) • basisVec ⟨0, by omega⟩ + s • basisVec i) := by
  let z : Fin d := ⟨0, by omega⟩
  have hiz : i ≠ z := fun h => hi (congrArg Fin.val h)
  constructor
  · unfold minkowskiForm
    rw [symm_quad_two (minkowskiMatrix_isSymm d) 1 s z i]
    have hzz : minkowskiMatrix d z z = -1 := by simp [minkowskiMatrix, z]
    have hii : minkowskiMatrix d i i = 1 := by simp [minkowskiMatrix, hi]
    have hzi : minkowskiMatrix d z i = 0 := by
      simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hiz.symm]
    rw [hzz, hii, hzi, hs]
    ring
  · intro hzero
    have hz := congrFun hzero z
    simp [basisVec, z, hiz.symm] at hz

/-- Rational Pythagorean null vector `5 e₀ + 3 eᵢ + 4 eⱼ` for distinct spatial indices `i, j ≥ 1`. -/
theorem isNull_pythagorean {d : ℕ} (hd : 3 ≤ d)
    (i j : Fin d) (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hij : i ≠ j) :
    IsNull ((5 : ℝ) • basisVec ⟨0, by omega⟩ + (3 : ℝ) • basisVec i + (4 : ℝ) • basisVec j) := by
  let z : Fin d := ⟨0, by omega⟩
  have hiz : i ≠ z := fun h => hi (congrArg Fin.val h)
  have hjz : j ≠ z := fun h => hj (congrArg Fin.val h)
  constructor
  · unfold minkowskiForm
    rw [symm_quad_three (minkowskiMatrix_isSymm d) 5 3 4 z i j]
    have hzz : minkowskiMatrix d z z = -1 := by simp [minkowskiMatrix, z]
    have hii : minkowskiMatrix d i i = 1 := by simp [minkowskiMatrix, hi]
    have hjj : minkowskiMatrix d j j = 1 := by simp [minkowskiMatrix, hj]
    have hzi : minkowskiMatrix d z i = 0 := by
      simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hiz.symm]
    have hzj : minkowskiMatrix d z j = 0 := by
      simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hjz.symm]
    have hij' : minkowskiMatrix d i j = 0 := by
      simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hij]
    rw [hzz, hii, hjj, hzi, hzj, hij']
    ring
  · intro hzero
    have hz := congrFun hzero z
    simp [basisVec, z, hiz.symm, hjz.symm] at hz

/-- **Part C1 (Core Null-Cone Lemma).**
In dimension `d ≥ 3` with Minkowski signature `(-, +, …, +)`, a symmetric
matrix `A` whose quadratic form `k ⬝ A k` vanishes on every null vector `k` is
a unique scalar multiple of the Minkowski metric matrix `G`. -/
theorem symm_eq_smul_minkowski_of_null_vanish {d : ℕ} (hd : 3 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hSymm : A.IsSymm)
    (hNull : ∀ k : Fin d → ℝ, IsNull k → k ⬝ᵥ (A *ᵥ k) = 0) :
    ∃! f : ℝ, A = f • minkowskiMatrix d := by
  let z : Fin d := ⟨0, by omega⟩
  have hdiag_and_tz : ∀ i : Fin d, i.val ≠ 0 → A i i = -A z z ∧ A z i = 0 := by
    intro i hi
    have hpos := hNull _ (isNull_time_add_space hd i hi 1 (by norm_num))
    have hneg := hNull _ (isNull_time_add_space hd i hi (-1) (by norm_num))
    rw [symm_quad_two hSymm 1 1 z i] at hpos
    rw [symm_quad_two hSymm 1 (-1) z i] at hneg
    constructor <;> linarith
  have hspatial_off : ∀ i j : Fin d, i.val ≠ 0 → j.val ≠ 0 → i ≠ j → A i j = 0 := by
    intro i j hi hj hij
    have hpyth := hNull _ (isNull_pythagorean hd i j hi hj hij)
    rw [symm_quad_three hSymm 5 3 4 z i j] at hpyth
    obtain ⟨hii, hzi⟩ := hdiag_and_tz i hi
    obtain ⟨hjj, hzj⟩ := hdiag_and_tz j hj
    linarith
  refine ⟨-A z z, ?_, ?_⟩
  · ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, minkowskiMatrix]
    by_cases hi : i.val = 0
    · have hiz : i = z := Fin.ext hi
      subst hiz
      by_cases hj : j.val = 0
      · have hjz : j = z := Fin.ext hj
        subst hjz
        simp [z]
      · have hne : z ≠ j := fun h => hj (congrArg Fin.val h.symm)
        rw [Matrix.diagonal_apply_ne _ hne, mul_zero]
        exact (hdiag_and_tz j hj).2
    · by_cases hj : j.val = 0
      · have hjz : j = z := Fin.ext hj
        subst hjz
        have hne : i ≠ z := fun h => hi (congrArg Fin.val h)
        rw [Matrix.diagonal_apply_ne _ hne, mul_zero]
        have hsym : A i z = A z i := congrFun (congrFun hSymm.eq z) i
        rw [hsym]
        exact (hdiag_and_tz i hi).2
      · by_cases hij : i = j
        · subst hij
          simp [hi, (hdiag_and_tz i hi).1]
        · rw [Matrix.diagonal_apply_ne _ hij, mul_zero]
          exact hspatial_off i j hi hj hij
  · intro f hf
    have hzz := congrFun (congrFun hf z) z
    simp [minkowskiMatrix, z] at hzz
    linarith

/-! ### Part C2: Local Rindler Horizon Thermodynamics and Clausius Relation -/

/-- The gravitational coupling constant `(2π) / (ħ η c)` determined by horizon
thermodynamics. Notice that the boost parameter `κ` cancels identically.
In Jacobson's shared-pencil normalization (`c = 1`), this equals `2π / (ħ η)`. -/
noncomputable def couplingConstant (ħ η c : ℝ) : ℝ :=
  2 * Real.pi / (ħ * η * c)

/-- Newton's gravitational constant in Jacobson's thermodynamic units (`c_light = 1`):
`G_N = 1 / (4 ħ η)` (Jacobson 1995, matching Bekenstein–Hawking `η = 1 / (4 ħ G_N)`). -/
noncomputable def newtonG (ħ η : ℝ) : ℝ :=
  1 / (4 * ħ * η)

theorem couplingConstant_jacobson_norm (ħ η : ℝ) :
    couplingConstant ħ η 1 = 2 * Real.pi / (ħ * η) := by
  simp [couplingConstant]

theorem couplingConstant_eq_eight_pi_newtonG (ħ η : ℝ) (hħ : ħ ≠ 0) (hη : η ≠ 0) :
    couplingConstant ħ η 1 = 8 * Real.pi * newtonG ħ η := by
  unfold couplingConstant newtonG
  field_simp
  ring

theorem couplingConstant_general_newtonG (ħ η c : ℝ)
    (hħ : ħ ≠ 0) (hη : η ≠ 0) (hc : c ≠ 0) :
    couplingConstant ħ η c = 8 * Real.pi * (newtonG ħ η / c) := by
  unfold couplingConstant newtonG
  field_simp
  ring

/-- Pointwise geometric and thermodynamic data of a local Rindler horizon at a
spacetime point, prior to imposing the Clausius equilibrium relation.
Separating `HorizonGeometry` from `HorizonThermo` allows stating both directions
of the equivalence `Clausius ⇔ Einstein` (Part C4). -/
structure HorizonGeometry (d : ℕ) where
  /-- Local stress-energy tensor `T_{ab}` in a local Lorentz frame. -/
  T : Matrix (Fin d) (Fin d) ℝ
  /-- Local Ricci curvature tensor `R_{ab}` in the same local Lorentz frame. -/
  R : Matrix (Fin d) (Fin d) ℝ
  /-- Symmetry of the stress-energy tensor `T_{ab} = T_{ba}`. -/
  T_symm : T.IsSymm
  /-- Symmetry of the Ricci curvature tensor `R_{ab} = R_{ba}`. -/
  R_symm : R.IsSymm
  /-- Entropy per unit horizon area `η` in Jacobson's proportionality `dS = η δA`
  (Bekenstein 1973; Hawking 1975; Jacobson 1995). -/
  η : ℝ
  /-- Positivity of entropy density `η > 0`. -/
  η_pos : 0 < η
  /-- Reduced Planck constant `ħ`. -/
  ħ : ℝ
  /-- Positivity of `ħ > 0`. -/
  ħ_pos : 0 < ħ
  /-- Boost parameter (surface gravity / acceleration) `κ` of the local Rindler horizon. -/
  κ : ℝ
  /-- Positivity of the boost parameter `κ > 0`. -/
  κ_pos : 0 < κ
  /-- Positive affine-area pencil ratio `c > 0` relating the horizon area change
  to `k ⬝ R k` (in Jacobson 1995 Eqs. (3) & (6), both `δQ` and `δA` share the
  same positive past-horizon integral `∫ (-λ) dλ dA`, corresponding to `c = 1`). -/
  c : ℝ
  /-- Positivity of the focusing normalization `c > 0`. -/
  c_pos : 0 < c
  /-- Heat (energy) flux `δQ(k)` across the local Rindler horizon generated by null `k`. -/
  deltaQ : (Fin d → ℝ) → ℝ
  /-- Area change `δA(k)` of the local Rindler horizon generated by null `k`. -/
  deltaA : (Fin d → ℝ) → ℝ
  /-- Unruh temperature `T_U` of the local Rindler horizon. -/
  TU : ℝ
  /-- Energy / heat flux across the local past Rindler horizon
  `δQ = -κ ∫ λ T_{ab} kᵃ kᵇ dλ dA` (Jacobson 1995, Eq. (3)), normalized by the
  positive past-horizon affine-area integral `∫ (-λ) dλ dA > 0` (`λ < 0`). -/
  heat_flux : ∀ k : Fin d → ℝ, IsNull k → deltaQ k = κ * (k ⬝ᵥ (T *ᵥ k))
  /-- Unruh temperature `T_U = ħ κ / (2π)` of a local Rindler horizon with
  boost parameter `κ` (Unruh 1976; Jacobson 1995). -/
  unruh_temp : TU = ħ * κ / (2 * Real.pi)
  /-- First-order Raychaudhuri focusing `dθ/dλ = -R_{ab} kᵃ kᵇ` with vanishing
  expansion (`θ = 0`) and shear (`σ = 0`) at the bifurcation point `λ = 0`,
  integrated over the past local Rindler horizon (`λ < 0`), giving
  `θ(λ) = -λ R_{ab} kᵃ kᵇ` and `δA = ∫ θ dλ dA = (∫ (-λ) dλ dA) R_{ab} kᵃ kᵇ = c (k ⬝ R k)`
  with `c > 0` (`c = 1` in Jacobson's shared-pencil normalization).
  This is a theorem of Lorentzian geometry not yet in Mathlib.
  Note on sign: on the past horizon `λ < 0`, `-λ > 0` cancels the focusing minus
  sign in `dθ/dλ = -R(k, k)`, matching `δQ = -κ ∫ λ T(k, k) dλ dA` (Jacobson 1995,
  Eqs. (3) & (6)) and yielding attractive gravity `+8π G_N T`. -/
  raychaudhuri_area : ∀ k : Fin d → ℝ, IsNull k → deltaA k = c * (k ⬝ᵥ (R *ᵥ k))

/-- Local Rindler horizon thermodynamics at a spacetime point, adding the
Clausius equilibrium relation `δQ = T_U dS = T_U η δA` (Jacobson 1995, Eq. (1))
for every null horizon generator `k`. -/
structure HorizonThermo (d : ℕ) extends HorizonGeometry d where
  /-- Clausius equilibrium relation `δQ = T_U dS = T_U η δA` across every local
  Rindler horizon (Jacobson 1995, Phys. Rev. Lett. 75:1260). -/
  clausius : ∀ k : Fin d → ℝ, IsNull k → deltaQ k = TU * η * deltaA k

/-- **Part C2 (Pointwise Jacobson Equation from Clausius).**
Given `HorizonThermo` at a point in dimension `d ≥ 3`, the boost parameter `κ`
cancels and the stress-energy and Ricci tensors satisfy
`(2π / (ħ η c)) • T = R + f • G` for a unique scalar `f : ℝ`. -/
theorem jacobson_pointwise {d : ℕ} (hd : 3 ≤ d) (H : HorizonThermo d) :
    ∃! f : ℝ, couplingConstant H.ħ H.η H.c • H.T = H.R + f • minkowskiMatrix d := by
  let α : ℝ := couplingConstant H.ħ H.η H.c
  have hħ : H.ħ ≠ 0 := ne_of_gt H.ħ_pos
  have hη : H.η ≠ 0 := ne_of_gt H.η_pos
  have hκ : H.κ ≠ 0 := ne_of_gt H.κ_pos
  have hc : H.c ≠ 0 := ne_of_gt H.c_pos
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hSymm : (α • H.T - H.R).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, H.T_symm.eq, H.R_symm.eq]
  have hNull : ∀ k : Fin d → ℝ, IsNull k → k ⬝ᵥ ((α • H.T - H.R) *ᵥ k) = 0 := by
    intro k hk
    have hQ := H.heat_flux k hk
    have hA := H.raychaudhuri_area k hk
    have hC := H.clausius k hk
    have hTU := H.unruh_temp
    have hrel : H.κ * (k ⬝ᵥ (H.T *ᵥ k)) =
        (H.ħ * H.κ / (2 * Real.pi)) * H.η * (H.c * (k ⬝ᵥ (H.R *ᵥ k))) := by
      calc
        H.κ * (k ⬝ᵥ (H.T *ᵥ k)) = H.deltaQ k := hQ.symm
        _ = H.TU * H.η * H.deltaA k := hC
        _ = (H.ħ * H.κ / (2 * Real.pi)) * H.η * (H.c * (k ⬝ᵥ (H.R *ᵥ k))) := by
          rw [hTU, hA]
    have hmatch : α * (k ⬝ᵥ (H.T *ᵥ k)) = k ⬝ᵥ (H.R *ᵥ k) := by
      dsimp only [α, couplingConstant]
      have hdenom : H.ħ * H.η * H.c ≠ 0 := by positivity
      field_simp [hpi, hκ] at hrel
      field_simp [hdenom]
      linarith
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hmatch, sub_self]
  obtain ⟨f, hf, huniq⟩ := symm_eq_smul_minkowski_of_null_vanish hd (α • H.T - H.R) hSymm hNull
  refine ⟨f, ?_, ?_⟩
  · exact eq_add_of_sub_eq' hf
  · intro f' hf'
    exact huniq f' (sub_eq_of_eq_add' hf')

/-- Pointwise Jacobson equation in Jacobson's standard shared-pencil
normalization (`c = 1`), giving coupling `2π / (ħ η) = 8π G_N`. -/
theorem jacobson_pointwise_standard {d : ℕ} (hd : 3 ≤ d) (H : HorizonThermo d)
    (hc : H.c = 1) :
    ∃! f : ℝ, (8 * Real.pi * newtonG H.ħ H.η) • H.T = H.R + f • minkowskiMatrix d := by
  have hconst : couplingConstant H.ħ H.η H.c = 8 * Real.pi * newtonG H.ħ H.η := by
    rw [hc, couplingConstant_eq_eight_pi_newtonG H.ħ H.η (ne_of_gt H.ħ_pos) (ne_of_gt H.η_pos)]
  simpa only [hconst] using jacobson_pointwise hd H

/-! ### Part C3: Abstract Divergence, Contracted Bianchi Identity, and Einstein's Equation -/

/-- Scalar multiple of the Minkowski metric tensor field `x ↦ f x • G`. -/
def scalarMetricField {M : Type*} (d : ℕ) (f : M → ℝ) : M → Matrix (Fin d) (Fin d) ℝ :=
  fun x => f x • minkowskiMatrix d

/-- Differential-geometric structure on a connected spacetime region `M` of
dimension `d`: a linear divergence `div` on `(0, 2)`-tensor fields, a linear
differential `extDeriv` (`d`) on scalar fields, local energy-momentum
conservation `div T = 0`, the contracted second Bianchi identity
`div R = (1/2) • d (tr_G R)`, metric compatibility `div (f • G) = d f`, and
connectedness (`d f = 0 → f` constant). -/
structure SpacetimeDiffGeom (M : Type*) (d : ℕ) where
  /-- Stress-energy tensor field `T` over the region `M`. -/
  T : M → Matrix (Fin d) (Fin d) ℝ
  /-- Ricci curvature tensor field `R` over the region `M`. -/
  R : M → Matrix (Fin d) (Fin d) ℝ
  /-- Covariant divergence operator `∇ᵃ` from tensor fields to covector fields. -/
  div : (M → Matrix (Fin d) (Fin d) ℝ) →ₗ[ℝ] (M → Fin d → ℝ)
  /-- Exterior derivative / differential `d` from scalar fields to covector fields. -/
  extDeriv : (M → ℝ) →ₗ[ℝ] (M → Fin d → ℝ)
  /-- Local energy-momentum conservation `∇ᵃ T_{ab} = 0` (Einstein 1915; Jacobson 1995). -/
  div_T_eq_zero : div T = 0
  /-- Contracted second Bianchi identity `∇ᵃ R_{ab} = (1/2) ∇_b (tr_G R)`.
  This is a theorem of Riemannian/Lorentzian geometry not yet in Mathlib. -/
  contracted_bianchi :
    div R = ((1 / 2 : ℝ)) • extDeriv (fun x => minkowskiTrace (R x))
  /-- Metric compatibility of the Levi-Civita connection `∇ᵃ (f g_{ab}) = ∇_b f`. -/
  div_scalar_metric : ∀ f : M → ℝ, div (scalarMetricField d f) = extDeriv f
  /-- Connectedness of the spacetime region `M`: every scalar field with
  vanishing differential `d f = 0` is constant on `M`. -/
  connected_const : ∀ f : M → ℝ, extDeriv f = 0 → ∃ c : ℝ, ∀ x : M, f x = c

/-- **Part C3 (Bianchi Determination of the Scalar Function `f`).**
Given `α • T(x) = R(x) + f(x) • G` across a connected spacetime region `M` with
`div T = 0`, contracted Bianchi `div R = (1/2) • d (tr_G R)`, and metric
compatibility `div (f • G) = d f`, there exists a constant `Λ : ℝ` such that
`f x = -(1/2) tr_G (R x) + Λ` for every `x : M`. -/
theorem bianchi_determines_scalar {M : Type*} {d : ℕ}
    (S : SpacetimeDiffGeom M d) (α : ℝ) (f : M → ℝ)
    (hEq : ∀ x : M, α • S.T x = S.R x + f x • minkowskiMatrix d) :
    ∃ Λ : ℝ, ∀ x : M, f x = -(1 / 2 : ℝ) * minkowskiTrace (S.R x) + Λ := by
  have hField : α • S.T = S.R + scalarMetricField d f := funext hEq
  have hDiv : (0 : M → Fin d → ℝ) =
      ((1 / 2 : ℝ)) • S.extDeriv (fun x => minkowskiTrace (S.R x)) + S.extDeriv f := by
    have h := congrArg S.div hField
    rw [map_smul, map_add, S.div_T_eq_zero, smul_zero, S.contracted_bianchi,
      S.div_scalar_metric] at h
    exact h
  have hZero : S.extDeriv (f + ((1 / 2 : ℝ)) • (fun x => minkowskiTrace (S.R x))) = 0 := by
    rw [map_add, map_smul, add_comm]
    exact hDiv.symm
  obtain ⟨Λ, hΛ⟩ := S.connected_const _ hZero
  refine ⟨Λ, fun x => ?_⟩
  have hx := hΛ x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
  linarith

/-- **Part C3 (Einstein Equation from Pointwise Proportionality and Bianchi).**
Substituting `f x = -(1/2) tr_G (R x) + Λ` into `α • T(x) = R(x) + f(x) • G`
gives Einstein's field equation with cosmological constant `Λ` at every point. -/
theorem einstein_of_proportional_and_bianchi {M : Type*} {d : ℕ}
    (S : SpacetimeDiffGeom M d) (α : ℝ) (f : M → ℝ)
    (hEq : ∀ x : M, α • S.T x = S.R x + f x • minkowskiMatrix d) :
    ∃ Λ : ℝ, ∀ x : M,
      S.R x - ((1 / 2 : ℝ) * minkowskiTrace (S.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = α • S.T x := by
  obtain ⟨Λ, hΛ⟩ := bianchi_determines_scalar S α f hEq
  refine ⟨Λ, fun x => ?_⟩
  have hx := hEq x
  rw [hΛ x, add_smul, neg_mul, neg_smul] at hx
  rw [hx, sub_eq_add_neg, add_assoc]

/-- A connected spacetime region `M` equipped with both the differential-geometric
structure `SpacetimeDiffGeom` and a local Rindler horizon geometry `horizon x`
at every point `x : M`, sharing universal physical constants `η, ħ, c` while
allowing the local boost acceleration `(horizon x).κ` to vary arbitrarily with `x`. -/
structure SpacetimeHorizonField (M : Type*) (d : ℕ) extends SpacetimeDiffGeom M d where
  /-- Universal entropy density per unit horizon area `η > 0` (Jacobson 1995). -/
  η : ℝ
  η_pos : 0 < η
  /-- Universal reduced Planck constant `ħ > 0`. -/
  ħ : ℝ
  ħ_pos : 0 < ħ
  /-- Universal positive focusing normalization `c > 0` (`c = 1` in Jacobson's normalization). -/
  c : ℝ
  c_pos : 0 < c
  /-- Local Rindler horizon geometry at each spacetime point `x : M`. -/
  horizon : M → HorizonGeometry d
  /-- Compatibility of the pointwise stress-energy tensor with the field `T`. -/
  horizon_T : ∀ x : M, (horizon x).T = T x
  /-- Compatibility of the pointwise Ricci tensor with the field `R`. -/
  horizon_R : ∀ x : M, (horizon x).R = R x
  /-- Compatibility of the pointwise entropy density with `η`. -/
  horizon_η : ∀ x : M, (horizon x).η = η
  /-- Compatibility of the pointwise Planck constant with `ħ`. -/
  horizon_ħ : ∀ x : M, (horizon x).ħ = ħ
  /-- Compatibility of the pointwise focusing normalization with `c`. -/
  horizon_c : ∀ x : M, (horizon x).c = c

/-- **Part C3 (Jacobson's Derivation of Einstein's Equation).**
If the Clausius relation `δQ = T_U η δA` holds for every null horizon generator
`k` at every point `x : M` of a connected `d`-dimensional spacetime region
(`d ≥ 3`), then there exists a cosmological constant `Λ : ℝ` such that
Einstein's field equation
`R(x) - (1/2) (tr_G R(x)) G + Λ G = (2π / (ħ η c)) T(x)`
holds at every point `x : M`. -/
theorem jacobson_einstein_equation {M : Type*} {d : ℕ} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d)
    (hClausius : ∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k) :
    ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ F.η F.c • F.T x := by
  have hPoint : ∀ x : M,
      ∃ f : ℝ, couplingConstant F.ħ F.η F.c • F.T x = F.R x + f • minkowskiMatrix d := by
    intro x
    let Hx : HorizonThermo d :=
      { toHorizonGeometry := F.horizon x
        clausius := fun k hk => by
          rw [F.horizon_η x]
          exact hClausius x k hk }
    obtain ⟨f, hf, _⟩ := jacobson_pointwise hd Hx
    refine ⟨f, ?_⟩
    have hf' : couplingConstant (F.horizon x).ħ (F.horizon x).η (F.horizon x).c •
        (F.horizon x).T = (F.horizon x).R + f • minkowskiMatrix d := hf
    rwa [F.horizon_ħ x, F.horizon_η x, F.horizon_c x, F.horizon_T x, F.horizon_R x] at hf'
  choose f hf using hPoint
  exact einstein_of_proportional_and_bianchi F.toSpacetimeDiffGeom
    (couplingConstant F.ħ F.η F.c) f hf

/-- **Part C3 (Jacobson's Einstein Equation in Standard Normalization `c = 1`).**
With `c = 1`, the gravitational coupling is `8π G_N` where `G_N = 1 / (4 ħ η)`. -/
theorem jacobson_einstein_equation_standard {M : Type*} {d : ℕ} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d) (hc : F.c = 1)
    (hClausius : ∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k) :
    ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG F.ħ F.η) • F.T x := by
  have hconst : couplingConstant F.ħ F.η F.c = 8 * Real.pi * newtonG F.ħ F.η := by
    rw [hc, couplingConstant_eq_eight_pi_newtonG F.ħ F.η (ne_of_gt F.ħ_pos) (ne_of_gt F.η_pos)]
  simpa only [hconst] using jacobson_einstein_equation hd F hClausius

/-! ### Part C4: Converse Direction and Clausius ⇔ Einstein Equivalence -/

/-- **Part C4 (Pointwise Converse).**
If `(2π / (ħ η c)) • T = R + f • G` holds for some scalar `f`, then the Clausius
relation `δQ(k) = T_U η δA(k)` holds for every null vector `k`. -/
theorem clausius_of_proportional_plus_metric {d : ℕ} (H : HorizonGeometry d)
    (hEq : ∃ f : ℝ, couplingConstant H.ħ H.η H.c • H.T = H.R + f • minkowskiMatrix d) :
    ∀ k : Fin d → ℝ, IsNull k → H.deltaQ k = H.TU * H.η * H.deltaA k := by
  obtain ⟨f, hf⟩ := hEq
  intro k hk
  have hħ : H.ħ ≠ 0 := ne_of_gt H.ħ_pos
  have hη : H.η ≠ 0 := ne_of_gt H.η_pos
  have hc : H.c ≠ 0 := ne_of_gt H.c_pos
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hquad : couplingConstant H.ħ H.η H.c * (k ⬝ᵥ (H.T *ᵥ k)) = k ⬝ᵥ (H.R *ᵥ k) := by
    have hmul := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => k ⬝ᵥ (A *ᵥ k)) hf
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hmul
    have hnull : k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 := hk.1
    rw [hnull, mul_zero, add_zero] at hmul
    exact hmul
  rw [H.heat_flux k hk, H.unruh_temp, H.raychaudhuri_area k hk]
  rw [← hquad]
  unfold couplingConstant
  field_simp [hħ, hη, hc, hpi]

/-- **Part C4 (Pointwise Converse from Einstein's Equation).**
If the Einstein equation `R - (1/2) (tr_G R) G + Λ G = (2π / (ħ η c)) T` holds
at a point for some `Λ : ℝ`, then the Clausius relation holds for every null `k`. -/
theorem clausius_of_einstein_pointwise {d : ℕ} (H : HorizonGeometry d)
    (hEin : ∃ Λ : ℝ,
      H.R - ((1 / 2 : ℝ) * minkowskiTrace H.R) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant H.ħ H.η H.c • H.T) :
    ∀ k : Fin d → ℝ, IsNull k → H.deltaQ k = H.TU * H.η * H.deltaA k := by
  obtain ⟨Λ, hΛ⟩ := hEin
  apply clausius_of_proportional_plus_metric H
  refine ⟨-(1 / 2 : ℝ) * minkowskiTrace H.R + Λ, ?_⟩
  rw [← hΛ, add_smul, neg_mul, neg_smul, sub_eq_add_neg, add_assoc]

/-- **Part C4 (Pointwise Equivalence).**
In dimension `d ≥ 3`, given `HorizonGeometry`, the Clausius relation holds for
every null vector `k` if and only if `(2π / (ħ η c)) • T = R + f • G` for some `f`. -/
theorem clausius_iff_proportional_plus_metric {d : ℕ} (hd : 3 ≤ d) (H : HorizonGeometry d) :
    (∀ k : Fin d → ℝ, IsNull k → H.deltaQ k = H.TU * H.η * H.deltaA k) ↔
      ∃ f : ℝ, couplingConstant H.ħ H.η H.c • H.T = H.R + f • minkowskiMatrix d := by
  constructor
  · intro hC
    let HT : HorizonThermo d := { toHorizonGeometry := H, clausius := hC }
    obtain ⟨f, hf, _⟩ := jacobson_pointwise hd HT
    exact ⟨f, hf⟩
  · exact clausius_of_proportional_plus_metric H

/-- **Part C4 (Field-Level Converse).**
If Einstein's equation holds at every point of `M` for some constant `Λ : ℝ`,
then the Clausius relation holds for every null horizon generator `k` at every
point `x : M`. -/
theorem clausius_of_einstein_field {M : Type*} {d : ℕ}
    (F : SpacetimeHorizonField M d)
    (hEin : ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ F.η F.c • F.T x) :
    ∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k := by
  obtain ⟨Λ, hΛ⟩ := hEin
  intro x k hk
  have hpoint : (F.horizon x).deltaQ k =
      (F.horizon x).TU * (F.horizon x).η * (F.horizon x).deltaA k := by
    apply clausius_of_einstein_pointwise (F.horizon x) ⟨Λ, ?_⟩ k hk
    rw [F.horizon_R x, F.horizon_T x, F.horizon_ħ x, F.horizon_η x, F.horizon_c x]
    exact hΛ x
  rwa [F.horizon_η x] at hpoint

/-- **Part C4 (Master Equivalence: Clausius at Every Local Horizon ⇔ Einstein's Equation).**
Over a connected `d`-dimensional spacetime region `M` (`d ≥ 3`) equipped with
`SpacetimeHorizonField`, the Clausius relation `δQ = T_U η δA` holds for every
local Rindler horizon at every point if and only if Einstein's equation
`R - (1/2) (tr_G R) G + Λ G = (2π / (ħ η c)) T`
holds at every point for some cosmological constant `Λ : ℝ`. -/
theorem clausius_iff_einstein {M : Type*} {d : ℕ} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d) :
    (∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k) ↔
      (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η F.c • F.T x) :=
  ⟨jacobson_einstein_equation hd F, clausius_of_einstein_field F⟩

/-- **Part C4 (Master Equivalence in Standard Normalization `c = 1`, `G_N = 1 / (4 ħ η)`).** -/
theorem clausius_iff_einstein_standard {M : Type*} {d : ℕ} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d) (hc : F.c = 1) :
    (∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k) ↔
      (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = (8 * Real.pi * newtonG F.ħ F.η) • F.T x) := by
  have hconst : couplingConstant F.ħ F.η F.c = 8 * Real.pi * newtonG F.ħ F.η := by
    rw [hc, couplingConstant_eq_eight_pi_newtonG F.ħ F.η (ne_of_gt F.ħ_pos) (ne_of_gt F.η_pos)]
  simpa only [hconst] using clausius_iff_einstein hd F

/-! ### Axiom Audit -/

#print axioms Unification.Jacobson.minkowskiMatrix_isSymm
#print axioms Unification.Jacobson.minkowskiMatrix_mul_self
#print axioms Unification.Jacobson.minkowskiTrace_minkowskiMatrix
#print axioms Unification.Jacobson.minkowskiForm_eq
#print axioms Unification.Jacobson.minkowskiTrace_eq
#print axioms Unification.Jacobson.basisVec_dotProduct_mulVec
#print axioms Unification.Jacobson.symm_dotProduct_mulVec_comm
#print axioms Unification.Jacobson.symm_quad_add
#print axioms Unification.Jacobson.symm_quad_smul
#print axioms Unification.Jacobson.symm_quad_two
#print axioms Unification.Jacobson.symm_quad_three
#print axioms Unification.Jacobson.isNull_time_add_space
#print axioms Unification.Jacobson.isNull_pythagorean
#print axioms Unification.Jacobson.symm_eq_smul_minkowski_of_null_vanish
#print axioms Unification.Jacobson.couplingConstant_jacobson_norm
#print axioms Unification.Jacobson.couplingConstant_eq_eight_pi_newtonG
#print axioms Unification.Jacobson.couplingConstant_general_newtonG
#print axioms Unification.Jacobson.jacobson_pointwise
#print axioms Unification.Jacobson.jacobson_pointwise_standard
#print axioms Unification.Jacobson.bianchi_determines_scalar
#print axioms Unification.Jacobson.einstein_of_proportional_and_bianchi
#print axioms Unification.Jacobson.jacobson_einstein_equation
#print axioms Unification.Jacobson.jacobson_einstein_equation_standard
#print axioms Unification.Jacobson.clausius_of_proportional_plus_metric
#print axioms Unification.Jacobson.clausius_of_einstein_pointwise
#print axioms Unification.Jacobson.clausius_iff_proportional_plus_metric
#print axioms Unification.Jacobson.clausius_of_einstein_field
#print axioms Unification.Jacobson.clausius_iff_einstein
#print axioms Unification.Jacobson.clausius_iff_einstein_standard

end Unification.Jacobson
