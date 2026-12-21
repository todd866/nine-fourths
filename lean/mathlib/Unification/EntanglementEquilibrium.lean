import Unification.Curvature
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.LinearAlgebra.Matrix.Invertible

/-!
# Entanglement equilibrium (Jacobson 2016)

Pointwise stationarity, the chart equation, and conditional field constancy in Jacobson's 2016 argument
(T. Jacobson, Phys. Rev. Lett. 116, 201101 (2016), arXiv:1505.04753).

The 1995 argument in `Unification.Jacobson` uses a local Rindler horizon and a
null vector `k`. The 2016 argument uses a small geodesic ball and its rest
frame `u`. The Minkowski matrix `G = diag(-1, 1, …, 1)` and the normalisation
`G_N = 1/(4 ℏ η)` are the ones in `Unification.Jacobson`.

What is proved is the stationarity relation, eq. (23) of arXiv:1505.04753v4,
for a maximally symmetric reference of curvature scale `λ`:

`G_ab + λ g_ab + (2π / (ℏ η)) X g_ab = (2π / (ℏ η)) T_ab`.

One `BallVariation` gives a contraction in any stationary rest frame, with
`α = 2π / (ℏ η) = 8π G_N`. The timelike lemma recovers the tensor equation
from all such contractions with a common coefficient.

At each centre, `SmallBallStationarityOn` supplies a Lorentz frame and two
limit conditions as `ℓ → 0⁺`. The effective coefficient converges to the
same finite `L` in every rest frame, and the normalized residual converges
to zero. For the supplied frame, the existence of such a coefficient is
equivalent to the contracted field equation in every rest frame. The
coefficient is free to depend on `ℓ`, and the structure imposes no relation
between it and a ball's entropy variation.

Polarisation is the step from the frame-wise input to the tensor equation.
`chart_equation_of_small_ball_limit` expresses `G_ab + f g_ab = α T_ab` in
chart coordinates and recovers `f` as a smooth metric trace with `f = L`
on the chart domain. Contracted Bianchi and stress conservation then give
constancy on a connected open chart. Compatible charts give constancy across
a connected spacetime.

For conformal matter (`X = 0`), `L` is the limit of `λ` itself. For general
matter it is the limit of the effective coefficient. Jacobson's printed
eqs. (24)–(25) use the combination `λ - α δX`.

## Assumed, not derived

* **First-order stationarity.** The fixed-volume entropy variation satisfies
  `δS_area + δS_matter = 0` for every ball rest frame, with `δS_area = η δA`
  and `η > 0`.
* **The area-deficit formula.** At fixed volume, relative to a maximally
  symmetric reference of curvature `λ`, the leading area change of a small
  geodesic ball of radius `ℓ` is
  `δA = -(Ω_{d-2} ℓ^d / (d² - 1)) (G_ab + λ g_ab) u^a u^b`,
  where `Ω_{d-2}` is the area of the unit `(d-2)`-sphere (Jacobson 2016,
  eq. (22)). The reference Einstein tensor is `-λ g_ab`. The Minkowski
  reference `λ = 0` is eq. (7). Higher-order terms in `ℓ` are not part of
  this identity.
* **The modular Hamiltonian of the ball.** For the ball,
  `δS_matter = (2π / ℏ) δ⟨K⟩`, and in the same small-ball normalisation
  `δ⟨K⟩ = (Ω_{d-2} ℓ^d / (d² - 1)) (T_ab u^a u^b + X)`.
  For a conformal field, `X = 0` and `δ⟨K⟩` is proportional to `T_ab u^a u^b`.
  The scalar `X` is Jacobson's nonconformal correction; it does not depend on
  the rest frame. With `g_ab u^a u^b = -1`, stationarity keeps `X` as the
  coefficient `(2π / (ℏ η)) X` of `g_ab`. The paper's eq. (26) leaves `Λ`
  undetermined after `δX` is absorbed into the effective coefficient.

The module proves the timelike lemma, the stationarity relation for
`BallVariation` and its converse, and the agreement with the 1995 coupling.
-/

namespace Unification.EntanglementEquilibrium

open Matrix
open Unification.Jacobson (minkowskiMatrix minkowskiForm minkowskiTrace basisVec
  minkowskiMatrix_isSymm symm_quad_two symm_quad_three basisVec_dotProduct_mulVec)

/-! ### Unit timelike vectors and ball rest frames -/

/-- Unit timelike vector: `uᵀ G u = -1`, with `G` the Minkowski matrix of
`Unification.Jacobson` (signature `(-, +, …, +)`). -/
def IsUnitTimelike {d : ℕ} (u : Fin d → ℝ) : Prop :=
  minkowskiForm u u = -1

/-- Time component `u⁰`, or `0` if `d = 0`. -/
def timeCoord {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  if h : 0 < d then u ⟨0, h⟩ else 0

/-- A ball rest frame: a future-directed unit timelike vector (`uᵀ G u = -1`
and `u⁰ > 0`). Jacobson 2016 imposes the entanglement variation in every such
frame, not along a single timelike direction. -/
def IsRestFrame {d : ℕ} (u : Fin d → ℝ) : Prop :=
  IsUnitTimelike u ∧ 0 < timeCoord u

theorem IsRestFrame.unitTimelike {d : ℕ} {u : Fin d → ℝ} (hu : IsRestFrame u) :
    IsUnitTimelike u :=
  hu.1

/-! ### Probes on the future hyperboloid -/

private theorem isRestFrame_time_of_pos {d : ℕ} (hd : 0 < d) :
    IsRestFrame (basisVec (⟨0, by omega⟩ : Fin d)) := by
  let z : Fin d := ⟨0, by omega⟩
  constructor
  · unfold IsUnitTimelike minkowskiForm
    rw [basisVec_dotProduct_mulVec]
    simp [minkowskiMatrix]
  · rw [timeCoord, dite_eq_left (by omega : 0 < d)]
    have hz : (⟨0, show 0 < d by omega⟩ : Fin d) = z := Fin.ext rfl
    rw [hz]
    simp [basisVec, Pi.single_eq_same]

/-- The standard rest frame `e₀`. -/
theorem isRestFrame_time {d : ℕ} (hd : 2 ≤ d) :
    IsRestFrame (basisVec (⟨0, by omega⟩ : Fin d)) :=
  isRestFrame_time_of_pos (by omega)

/-- Rational boost ` (5/4) e₀ + s eᵢ ` in a spatial direction, with
`s = ±3/4`. These are future unit timelike:
`(5/4)² - (3/4)² = 1`. -/
theorem isRestFrame_boost {d : ℕ} (hd : 2 ≤ d) (i : Fin d) (hi : i.val ≠ 0)
    (s : ℝ) (hs : s ^ 2 = ((3 : ℝ) / 4) ^ 2) :
    IsRestFrame (((5 : ℝ) / 4) • basisVec (⟨0, by omega⟩ : Fin d) + s • basisVec i) := by
  let z : Fin d := ⟨0, by omega⟩
  have hiz : i ≠ z := fun h => hi (congrArg Fin.val h)
  constructor
  · unfold IsUnitTimelike minkowskiForm
    rw [symm_quad_two (minkowskiMatrix_isSymm d) ((5 : ℝ) / 4) s z i]
    have hzz : minkowskiMatrix d z z = -1 := by simp [minkowskiMatrix, z]
    have hii : minkowskiMatrix d i i = 1 := by simp [minkowskiMatrix, hi]
    have hzi : minkowskiMatrix d z i = 0 := by
      simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hiz.symm]
    rw [hzz, hii, hzi, hs]
    simp only [mul_zero, add_zero, mul_one]
    norm_num
  · rw [timeCoord, dite_eq_left (by omega : 0 < d)]
    have hz : (⟨0, show 0 < d by omega⟩ : Fin d) = z := Fin.ext rfl
    rw [hz]
    have hval :
        ((((5 : ℝ) / 4) • basisVec z + s • basisVec i) z) = (5 : ℝ) / 4 := by
      simp [basisVec, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hiz.symm, mul_zero, add_zero]
    rw [hval]
    norm_num

/-- Future unit timelike vector `3 e₀ + 2 eᵢ + 2 eⱼ` for distinct spatial
directions. `3² - 2² - 2² = 1`. -/
theorem isRestFrame_two_space {d : ℕ} (hd : 2 ≤ d) (i j : Fin d)
    (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hij : i ≠ j) :
    IsRestFrame ((3 : ℝ) • basisVec (⟨0, by omega⟩ : Fin d) +
      (2 : ℝ) • basisVec i + (2 : ℝ) • basisVec j) := by
  let z : Fin d := ⟨0, by omega⟩
  have hiz : i ≠ z := fun h => hi (congrArg Fin.val h)
  have hjz : j ≠ z := fun h => hj (congrArg Fin.val h)
  constructor
  · unfold IsUnitTimelike minkowskiForm
    rw [symm_quad_three (minkowskiMatrix_isSymm d) 3 2 2 z i j]
    have hzz : minkowskiMatrix d z z = -1 := by simp [minkowskiMatrix, z]
    have hii : minkowskiMatrix d i i = 1 := by simp [minkowskiMatrix, hi]
    have hjj : minkowskiMatrix d j j = 1 := by simp [minkowskiMatrix, hj]
    have hzi : minkowskiMatrix d z i = 0 := by
      simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hiz.symm]
    have hzj : minkowskiMatrix d z j = 0 := by
      simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hjz.symm]
    have hij0 : minkowskiMatrix d i j = 0 := by
      simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hij]
    rw [hzz, hii, hjj, hzi, hzj, hij0]
    ring
  · rw [timeCoord, dite_eq_left (by omega : 0 < d)]
    have hz : (⟨0, show 0 < d by omega⟩ : Fin d) = z := Fin.ext rfl
    rw [hz]
    have hval :
        ((3 : ℝ) • basisVec z + (2 : ℝ) • basisVec i + (2 : ℝ) • basisVec j) z =
          3 := by
      simp [basisVec, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hiz.symm, Pi.single_eq_of_ne hjz.symm, mul_zero, add_zero]
    rw [hval]
    norm_num

/-! ### The timelike lemma -/

/-- **Timelike lemma, rest frames.**
In positive spacetime dimension, if a symmetric matrix `M` satisfies `uᵀ M u = 0` for
every ball rest frame `u`, then `M = 0`.

Jacobson 2016 uses the variation in every rest frame. The future sheet is
enough: the proof only probes `e₀`, `(5/4) e₀ ± (3/4) eᵢ`, and
`3 e₀ + 2 eᵢ + 2 eⱼ`. -/
theorem symm_eq_zero_of_restFrame_vanish {d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin d) (Fin d) ℝ) (hSymm : M.IsSymm)
    (hRest : ∀ u : Fin d → ℝ, IsRestFrame u → u ⬝ᵥ (M *ᵥ u) = 0) :
    M = 0 := by
  let z : Fin d := ⟨0, by omega⟩
  have hMzz : M z z = 0 := by
    have h0 := hRest _ (isRestFrame_time_of_pos hd)
    rw [basisVec_dotProduct_mulVec] at h0
    simpa [z] using h0
  have hdiag : ∀ i : Fin d, i.val ≠ 0 → M i i = 0 ∧ M z i = 0 := by
    intro i hi
    have hd₂ : 2 ≤ d := by omega
    have hpos := hRest _ (isRestFrame_boost hd₂ i hi ((3 : ℝ) / 4) (by ring))
    have hneg := hRest _ (isRestFrame_boost hd₂ i hi (-((3 : ℝ) / 4)) (by ring))
    rw [symm_quad_two hSymm ((5 : ℝ) / 4) ((3 : ℝ) / 4) z i] at hpos
    rw [symm_quad_two hSymm ((5 : ℝ) / 4) (-((3 : ℝ) / 4)) z i] at hneg
    have hpos' : (15 / 8 : ℝ) * M z i + (9 / 16) * M i i = 0 := by
      have hrewrite :
          ((5 : ℝ) / 4) ^ 2 * M z z + 2 * ((5 : ℝ) / 4) * ((3 : ℝ) / 4) * M z i +
              ((3 : ℝ) / 4) ^ 2 * M i i =
            (15 / 8 : ℝ) * M z i + (9 / 16) * M i i := by
        rw [hMzz]
        ring
      linarith
    have hneg' : -((15 / 8 : ℝ) * M z i) + (9 / 16) * M i i = 0 := by
      have hrewrite :
          ((5 : ℝ) / 4) ^ 2 * M z z +
              2 * ((5 : ℝ) / 4) * (-((3 : ℝ) / 4)) * M z i +
              (-((3 : ℝ) / 4)) ^ 2 * M i i =
            -((15 / 8 : ℝ) * M z i) + (9 / 16) * M i i := by
        rw [hMzz]
        ring
      linarith
    constructor <;> linarith
  have hspatial_off : ∀ i j : Fin d, i.val ≠ 0 → j.val ≠ 0 → i ≠ j → M i j = 0 := by
    intro i j hi hj hij
    have hpy := hRest _ (isRestFrame_two_space (by omega) i j hi hj hij)
    rw [symm_quad_three hSymm 3 2 2 z i j] at hpy
    obtain ⟨hii, hzi⟩ := hdiag i hi
    obtain ⟨hjj, hzj⟩ := hdiag j hj
    linarith
  ext i j
  simp only [Matrix.zero_apply]
  by_cases hi : i.val = 0
  · have hiz : i = z := Fin.ext hi
    subst hiz
    by_cases hj : j.val = 0
    · have hjz : j = z := Fin.ext hj
      subst hjz
      exact hMzz
    · exact (hdiag j hj).2
  · by_cases hj : j.val = 0
    · have hjz : j = z := Fin.ext hj
      subst hjz
      have hsym : M i z = M z i := congrFun (congrFun hSymm.eq z) i
      rw [hsym]
      exact (hdiag i hi).2
    · by_cases hij : i = j
      · subst hij
        exact (hdiag i hi).1
      · exact hspatial_off i j hi hj hij

/-- **Timelike lemma, constant on rest frames.**
If `uᵀ M u = λ` for every ball rest frame `u`, then `M = -λ G`. -/
theorem symm_eq_neg_smul_minkowski_of_restFrame_const {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℝ) (hSymm : M.IsSymm) (c : ℝ)
    (hRest : ∀ u : Fin d → ℝ, IsRestFrame u → u ⬝ᵥ (M *ᵥ u) = c) :
    M = (-c) • minkowskiMatrix d := by
  have hSymm' : (M + c • minkowskiMatrix d).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hSymm.eq,
      (minkowskiMatrix_isSymm d).eq]
  have hzero : M + c • minkowskiMatrix d = 0 := by
    refine symm_eq_zero_of_restFrame_vanish (by omega) _ hSymm' ?_
    intro u hu
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hG : u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = -1 := hu.1
    rw [hRest u hu, hG]
    ring
  simpa [neg_smul] using eq_neg_of_add_eq_zero_left hzero

/-- **Timelike lemma.**
If a symmetric matrix satisfies `uᵀ M u = 0` for every unit timelike `u`
(`uᵀ G u = -1`, both sheets of the hyperboloid), then `M = 0`.

Every rest frame is unit timelike, so this is the form with the stronger
hypothesis. Jacobson only needs the rest-frame statement
`symm_eq_zero_of_restFrame_vanish`. -/
theorem symm_eq_zero_of_timelike_vanish {d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin d) (Fin d) ℝ) (hSymm : M.IsSymm)
    (hTimelike : ∀ u : Fin d → ℝ, IsUnitTimelike u → u ⬝ᵥ (M *ᵥ u) = 0) :
    M = 0 :=
  symm_eq_zero_of_restFrame_vanish hd M hSymm fun u hu => hTimelike u hu.1

/-- **Timelike lemma, constant value.**
If `uᵀ M u = λ` for every unit timelike `u`, then `M = -λ G`. -/
theorem symm_eq_neg_smul_minkowski_of_timelike_const {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℝ) (hSymm : M.IsSymm) (c : ℝ)
    (hTimelike : ∀ u : Fin d → ℝ, IsUnitTimelike u → u ⬝ᵥ (M *ᵥ u) = c) :
    M = (-c) • minkowskiMatrix d :=
  symm_eq_neg_smul_minkowski_of_restFrame_const hd M hSymm c fun u hu =>
    hTimelike u hu.1

/-- In spacetime dimension at least two, a nonzero symmetric matrix can
have zero contraction in one rest frame. The proof uses a spatial diagonal
projector and the rest frame `e₀`. -/
theorem exists_nonzero_symm_vanishing_on_one_restFrame {d : ℕ} (hd : 2 ≤ d) :
    ∃ (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ),
      M.IsSymm ∧ M ≠ 0 ∧ IsRestFrame u ∧ u ⬝ᵥ (M *ᵥ u) = 0 := by
  let time : Fin d := ⟨0, by omega⟩
  let space : Fin d := ⟨1, by omega⟩
  let M := Matrix.diagonal (basisVec space)
  have hne : time ≠ space := by simp [time, space, Fin.ext_iff]
  refine ⟨M, basisVec time, ?_, ?_, isRestFrame_time hd, ?_⟩
  · exact Matrix.isSymm_diagonal _
  · intro h
    have hentry := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A space space) h
    simp [M, basisVec] at hentry
  · rw [basisVec_dotProduct_mulVec]
    simp [M, basisVec, Pi.single_eq_of_ne hne]

/-- A direction-independent coefficient in the contracted stationarity
equation recovers the full tensor equation in a Lorentz frame. -/
theorem einstein_of_restFrame_contractions {d : ℕ} (hd : 2 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (c : ℝ)
    (h : ∀ u, IsRestFrame u → u ⬝ᵥ (A *ᵥ u) = c) :
    A + c • minkowskiMatrix d = 0 := by
  rw [symm_eq_neg_smul_minkowski_of_restFrame_const hd A hA c h,
    neg_smul, neg_add_cancel]

/-! ### Jacobson's coefficient and the 1995 coupling -/

/-- Surface area `Ω_{n-1} = 2 π^{n/2} / Γ(n/2)` of the unit sphere in `ℝⁿ`
(`n ≥ 1`). Jacobson's `Ω_{d-2}` is `unitSphereArea (d - 1)`. -/
noncomputable def unitSphereArea (n : ℕ) : ℝ :=
  2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)

theorem unitSphereArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < unitSphereArea n := by
  have harg : 0 < (n : ℝ) / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    positivity
  unfold unitSphereArea
  exact div_pos
    (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos harg)

/-- Fixed-volume area coefficient of a small geodesic ball,
`Ω_{d-2} ℓ^d / (d² - 1)` (Jacobson 2016). -/
noncomputable def areaDeficitCoefficient (d : ℕ) (ℓ : ℝ) : ℝ :=
  unitSphereArea (d - 1) * ℓ ^ d / ((d : ℝ) ^ 2 - 1)

theorem areaDeficitCoefficient_pos {d : ℕ} (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    0 < areaDeficitCoefficient d ℓ := by
  have hΩ : 0 < unitSphereArea (d - 1) := unitSphereArea_pos (by omega)
  have hden : 0 < (d : ℝ) ^ 2 - 1 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  unfold areaDeficitCoefficient
  exact div_pos (mul_pos hΩ (pow_pos hℓ d)) hden

@[deprecated Unification.Jacobson.couplingConstant (since := "2026-12-13")]
alias couplingConstant := Unification.Jacobson.couplingConstant

@[deprecated Unification.Jacobson.newtonG (since := "2026-12-13")]
alias newtonG := Unification.Jacobson.newtonG

set_option linter.deprecated false in
theorem couplingConstant_eq_jacobson (ħ η : ℝ) :
    couplingConstant ħ η = Unification.Jacobson.couplingConstant ħ η :=
  rfl

set_option linter.deprecated false in
theorem newtonG_eq_jacobson (ħ η : ℝ) :
    newtonG ħ η = Unification.Jacobson.newtonG ħ η :=
  rfl

theorem couplingConstant_eq_eight_pi_newtonG (ħ η : ℝ) :
    Unification.Jacobson.couplingConstant ħ η = 8 * Real.pi * Unification.Jacobson.newtonG ħ η :=
  Unification.Jacobson.couplingConstant_eq_eight_pi_newtonG ħ η

/-- `8π G_N` here is `Jacobson.couplingConstant`. -/
theorem eight_pi_newtonG_eq_jacobson_coupling (ħ η : ℝ) :
    8 * Real.pi * Unification.Jacobson.newtonG ħ η = Unification.Jacobson.couplingConstant ħ η :=
  (Unification.Jacobson.couplingConstant_eq_eight_pi_newtonG ħ η).symm

/-- Einstein tensor `G_ab = R_ab - (1/2) (tr_G R) g_ab`. -/
noncomputable def einsteinTensor {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  R - ((1 / 2 : ℝ) * minkowskiTrace R) • minkowskiMatrix d

/-- Algebraic comparison with Jacobson 1995 for a supplied scalar `Λ`.
Unfolding `einsteinTensor` and rewriting the coupling puts
`G_ab + Λ g_ab = 8π G_N T_ab` in the 1995 form. -/
theorem entanglement_matches_jacobson (ħ η Λ : ℝ) {d : ℕ}
    (R T : Matrix (Fin d) (Fin d) ℝ) :
    8 * Real.pi * Unification.Jacobson.newtonG ħ η = Unification.Jacobson.couplingConstant ħ η ∧
      ((einsteinTensor R + Λ • minkowskiMatrix d =
          (8 * Real.pi * Unification.Jacobson.newtonG ħ η) • T) ↔
        (R - ((1 / 2 : ℝ) * minkowskiTrace R) • minkowskiMatrix d +
            Λ • minkowskiMatrix d =
          Unification.Jacobson.couplingConstant ħ η • T)) := by
  refine ⟨eight_pi_newtonG_eq_jacobson_coupling ħ η, ?_⟩
  constructor
  · intro h
    simpa [einsteinTensor, eight_pi_newtonG_eq_jacobson_coupling] using h
  · intro h
    simpa [einsteinTensor, eight_pi_newtonG_eq_jacobson_coupling] using h

/-! ### Ball variation -/


/-! ### Entanglement equilibrium and the stationarity relation -/








/-! ### Small balls on a chart and constancy of the field coefficient -/

section CosmologicalField

open Unification.Geometry
open Filter Topology
open scoped BigOperators ContDiff

noncomputable section

variable {d : ℕ}

@[deprecated Unification.Geometry.div_scalar_metric (since := "2026-12-13")]
alias div_scalar_metric := Unification.Geometry.div_scalar_metric

private theorem divTensor_add (m : Metric d) (A B : Tensor d) (b : Fin d) :
    divTensor m (A + B) b = divTensor m A b + divTensor m B b := by
  simp only [divTensor, Matrix.add_apply, map_add, mul_add, add_add_add_comm,
    Finset.sum_add_distrib, add_sub_add_comm]

private theorem divTensor_const_smul (m : Metric d) (A : Tensor d) (α : ℝ) (b : Fin d) :
    divTensor m (C (d := d) α • A) b = C α * divTensor m A b := by
  simp only [divTensor, Matrix.smul_apply, smul_eq_mul, D_mul, D_const, zero_mul, zero_add,
    mul_left_comm (gamma m _ _ _), ← mul_add, ← Finset.mul_sum, ← mul_sub,
    mul_left_comm (m.inv _ _)]

private theorem divTensor_congr_at (m : Metric d) (A B : Tensor d) (p : Vec d) (b : Fin d)
    (h : ∀ᶠ q in 𝓝 p, ∀ a c, ev q (A a c) = ev q (B a c)) :
    ev p (divTensor m A b) = ev p (divTensor m B b) := by
  have hval := h.self_of_nhds
  have hdiff (i a c : Fin d) : ev p (D i (A a c)) = ev p (D i (B a c)) := by
    have heq : (A a c).val =ᶠ[𝓝 p] (B a c).val := h.mono fun q hq => hq a c
    exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (Pi.single i 1)) (heq.fderiv_eq (𝕜 := ℝ))
  simp only [divTensor, map_sum, map_mul, map_sub, map_add, hval, hdiff]

/-- The field equation on a chart domain, with a single coupling `α`
(`8π G_N` in the ball application).
The small-ball theorem supplies the chart equation and the smooth metric
coefficient `f`. `contracted_bianchi` and `stress_conserved` are local inputs
on this chart. At a normal point, the first is supplied by
`Curvature.einsteinTrace_divergence_zero_normal`. -/
structure CosmologicalFieldOn (s : Set (Vec d)) (m : Metric d) (T : Tensor d)
    (f : Scalar d) (α : ℝ) : Prop where
  field_equation : ∀ p ∈ s, ∀ a b,
    ev p ((Curvature.einsteinTrace m + f • m.g) a b) = ev p ((C (d := d) α • T) a b)
  contracted_bianchi : ∀ p ∈ s, ∀ b, ev p (divTensor m (Curvature.einsteinTrace m) b) = 0
  stress_conserved : ∀ p ∈ s, ∀ b, ev p (divTensor m T b) = 0

/-- Smart constructor for `CosmologicalFieldOn` that discharges `contracted_bianchi`
unconditionally across the entire chart via `Curvature.einsteinTrace_divergence_zero`
(derived from the full-chart second Bianchi identity in `Unification.Geometry`). -/
theorem CosmologicalFieldOn.ofSecondBianchi {s : Set (Vec d)} {m : Metric d} {T : Tensor d}
    {f : Scalar d} {α : ℝ}
    (field_equation : ∀ p ∈ s, ∀ a b,
      ev p ((Curvature.einsteinTrace m + f • m.g) a b) = ev p ((C (d := d) α • T) a b))
    (stress_conserved : ∀ p ∈ s, ∀ b, ev p (divTensor m T b) = 0) :
    CosmologicalFieldOn s m T f α where
  field_equation := field_equation
  contracted_bianchi p _ b := by
    rw [Curvature.einsteinTrace_divergence_zero m b, map_zero]
  stress_conserved := stress_conserved

/-- In one tangent Lorentz frame, the normalized stationarity residual tends
to zero in each rest frame as the radius tends to zero from above. The
effective coefficient may vary with radius and direction before the limit.
Its finite limit `L` is a single scalar for all directions. -/
theorem einstein_of_small_ball_limit (hd : 2 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (coefficient : ℝ → Vec d → ℝ) (L : ℝ)
    (hLimit : ∀ u, IsRestFrame u → Tendsto (fun ℓ => coefficient ℓ u) (𝓝[>] 0) (𝓝 L))
    (hStationary : ∀ u, IsRestFrame u →
      Tendsto (fun ℓ => u ⬝ᵥ (A *ᵥ u) - coefficient ℓ u) (𝓝[>] 0) (𝓝 0)) :
    A + L • minkowskiMatrix d = 0 := by
  apply einstein_of_restFrame_contractions hd hA
  intro u hu
  have h := tendsto_nhds_unique (tendsto_const_nhds.sub (hLimit u hu)) (hStationary u hu)
  exact sub_eq_zero.mp h

/-- At each centre `p`, `P` takes Lorentz-frame components to chart
components. For a given `P`, the existence of `coefficient` with the two
limits in `in_frames` is equivalent to the contraction of
`G_ab + L p * g_ab = α * T_ab` in every rest frame. Uniqueness of the
residual's limit gives the contraction, and `fun _ _ => L p` witnesses the
converse. The coefficient can vary with radius and direction before the
limit, and no field identifies it with a ball's entropy variation. -/
structure SmallBallStationarityOn (s : Set (Vec d)) (m : Metric d) (T : Tensor d)
    (α : ℝ) (L : Vec d → ℝ) : Prop where
  stress_symm : T.IsSymm
  in_frames : ∀ p ∈ s, ∃ (P : Matrix (Fin d) (Fin d) ℝ) (coefficient : ℝ → Vec d → ℝ),
      IsUnit P ∧ Pᵀ * atPoint p m.g * P = minkowskiMatrix d ∧
      (∀ u, IsRestFrame u → Tendsto (fun ℓ => coefficient ℓ u) (𝓝[>] 0) (𝓝 (L p))) ∧
      (∀ u, IsRestFrame u →
        Tendsto (fun ℓ =>
          u ⬝ᵥ ((Pᵀ * atPoint p (Curvature.einsteinTrace m - C (d := d) α • T) * P) *ᵥ u) -
            coefficient ℓ u) (𝓝[>] 0) (𝓝 0))

/-- Polarisation turns the frame-wise field equation supplied by the
small-ball limits into a tensor equation. Tracing with the inverse metric
recovers the smooth chart coefficient and proves it agrees with `L`. -/
theorem chart_equation_of_small_ball_limit (hd : 2 ≤ d) {s : Set (Vec d)}
    {m : Metric d} {T : Tensor d} {α : ℝ} {L : Vec d → ℝ}
    (hBalls : SmallBallStationarityOn s m T α L) :
    ∃ f : Scalar d, (∀ p ∈ s, ev p f = L p) ∧
      ∀ p ∈ s, ∀ a b,
        ev p ((Curvature.einsteinTrace m + f • m.g) a b) = ev p ((C (d := d) α • T) a b) := by
  let A := Curvature.einsteinTrace m - C (d := d) α • T
  have hA : A.IsSymm := by
    apply Matrix.IsSymm.ext
    intro a b
    unfold A
    simp only [Matrix.sub_apply, Matrix.smul_apply, Curvature.einsteinTrace_eq,
      Unification.Geometry.einsteinTensor, (ricci_symmetric m).apply a b, m.symm b a,
      hBalls.stress_symm.apply a b]
  let f : Scalar d := C (-(d : ℝ)⁻¹) * (A * m.inv).trace
  have hpoint (p : Vec d) (hp : p ∈ s) : atPoint p A = -(L p) • atPoint p m.g := by
    obtain ⟨P, coefficient, hP, hMetric, hLimit, hStationary⟩ := hBalls.in_frames p hp
    have hAt : (atPoint p A).IsSymm := by
      ext a b
      exact congrArg (ev p) (congrFun (congrFun hA.eq a) b)
    have hFrame : (Pᵀ * atPoint p A * P).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hAt.eq, mul_assoc]
    have h := einstein_of_small_ball_limit hd hFrame coefficient (L p) hLimit hStationary
    apply ((Matrix.isUnit_transpose (A := P)).mpr hP).mul_left_cancel
    apply hP.mul_right_cancel
    calc
      Pᵀ * atPoint p A * P = -(L p • minkowskiMatrix d) := eq_neg_of_add_eq_zero_left h
      _ = Pᵀ * (-(L p) • atPoint p m.g) * P := by
        rw [mul_smul_comm, smul_mul_assoc, hMetric, neg_smul]
  have hf (p : Vec d) (hp : p ∈ s) : ev p f = L p := by
    have htrace : ev p (A * m.inv).trace = (atPoint p A * atPoint p m.inv).trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, atPoint]
    have hInv : atPoint p m.g * atPoint p m.inv = 1 := by
      ext a b
      have h := congrArg (fun M : Tensor d => ev p (M a b)) m.inverse
      simpa [atPoint, Matrix.mul_apply, Matrix.one_apply, apply_ite] using h
    have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    change ev p (C (-(d : ℝ)⁻¹) * (A * m.inv).trace) = _
    rw [map_mul, htrace, hpoint p hp, smul_mul_assoc, hInv, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    change -(d : ℝ)⁻¹ * (-(L p) * d) = L p
    field_simp
  refine ⟨f, hf, fun p hp a b => ?_⟩
  have h := congrFun (congrFun (hpoint p hp) a) b
  simp only [atPoint, A, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul] at h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hf p hp]
  linarith

/-- With contracted Bianchi, the coefficient gradient equals `α ∇^a T_ab`.
The field equation holds in a neighbourhood so it can be differentiated at `p`. -/
theorem cosmologicalTerm_partial_eq_stress_divergence {m : Metric d} {T : Tensor d}
    {f : Scalar d} {α : ℝ} {p : Vec d} (b : Fin d)
    (hEq : ∀ᶠ q in 𝓝 p, ∀ a c,
      ev q ((Curvature.einsteinTrace m + f • m.g) a c) = ev q ((C (d := d) α • T) a c))
    (hBianchi : ev p (divTensor m (Curvature.einsteinTrace m) b) = 0) :
    ev p (D b f) = α * ev p (divTensor m T b) := by
  have hdiv := divTensor_congr_at m _ _ p b hEq
  rw [divTensor_add, Unification.Geometry.div_scalar_metric, divTensor_const_smul, map_add, map_mul,
    hBianchi, zero_add] at hdiv
  exact hdiv

/-- Hypothesis-free chart form of `cosmologicalTerm_partial_eq_stress_divergence`:
discharges contracted Bianchi across the chart via `Curvature.einsteinTrace_divergence_zero`
with no `NormalAt` or `hBianchi` hypothesis. -/
theorem cosmologicalTerm_partial_eq_stress_divergence_ofSecondBianchi {m : Metric d} {T : Tensor d}
    {f : Scalar d} {α : ℝ} {p : Vec d} (b : Fin d)
    (hEq : ∀ᶠ q in 𝓝 p, ∀ a c,
      ev q ((Curvature.einsteinTrace m + f • m.g) a c) = ev q ((C (d := d) α • T) a c)) :
    ev p (D b f) = α * ev p (divTensor m T b) :=
  cosmologicalTerm_partial_eq_stress_divergence b hEq
    (by rw [Curvature.einsteinTrace_divergence_zero m b, map_zero])

/-- At a normal point, the curvature theorem supplies contracted Bianchi. -/
theorem cosmologicalTerm_partial_eq_stress_divergence_normal {m : Metric d} {T : Tensor d}
    {f : Scalar d} {α : ℝ} {p : Vec d} (hn : NormalAt m p) (b : Fin d)
    (hEq : ∀ᶠ q in 𝓝 p, ∀ a c,
      ev q ((Curvature.einsteinTrace m + f • m.g) a c) = ev q ((C (d := d) α • T) a c)) :
    ev p (D b f) = α * ev p (divTensor m T b) :=
  cosmologicalTerm_partial_eq_stress_divergence b hEq
    (Curvature.einsteinTrace_divergence_zero_normal hn b)

/-- Conservation sets the stress divergence to zero, giving `∇_b f = 0`. -/
theorem cosmologicalTerm_partial_eq_zero {s : Set (Vec d)} {m : Metric d} {T : Tensor d}
    {f : Scalar d} {α : ℝ} (hs : IsOpen s) (h : CosmologicalFieldOn s m T f α)
    {p : Vec d} (hp : p ∈ s) (b : Fin d) : ev p (D b f) = 0 := by
  have hpartial := cosmologicalTerm_partial_eq_stress_divergence b (by
    filter_upwards [hs.mem_nhds hp] with q hq
    exact h.field_equation q hq) (h.contracted_bianchi p hp b)
  simpa only [h.stress_conserved p hp b, mul_zero] using hpartial

/-- On a connected open chart domain the full metric coefficient is constant. -/
theorem cosmologicalTerm_constant_on_chart {s : Set (Vec d)} {m : Metric d} {T : Tensor d}
    {f : Scalar d} {α : ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    (h : CosmologicalFieldOn s m T f α) : ∃ c : ℝ, ∀ p ∈ s, ev p f = c := by
  have hf : Differentiable ℝ f.val :=
    (show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp)
  refine hs.exists_is_const_of_fderiv_eq_zero hconn hf.differentiableOn fun p hp => ?_
  change fderiv ℝ f.val p = 0
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = ∑ b : Fin d, v b • (Pi.single b (1 : ℝ) : Vec d) := by
    ext b
    simp [Pi.single_apply, mul_ite]
  have hpartial : ∀ b, fderiv ℝ f.val p (Pi.single b 1) = 0 :=
    cosmologicalTerm_partial_eq_zero hs h hp
  rw [hv, map_sum]
  simp [hpartial]

/-- On a connected open chart, the frame-wise field equation supplied by the
small-ball limits, contracted Bianchi, and stress conservation give one
constant limiting metric coefficient. -/
theorem cosmologicalTerm_constant_on_chart_of_small_ball_limit (hd : 2 ≤ d)
    {s : Set (Vec d)} {m : Metric d} {T : Tensor d} {α : ℝ} {L : Vec d → ℝ}
    (hs : IsOpen s) (hconn : IsPreconnected s) (hBalls : SmallBallStationarityOn s m T α L)
    (hBianchi : ∀ p ∈ s, ∀ b, ev p (divTensor m (Curvature.einsteinTrace m) b) = 0)
    (hConserved : ∀ p ∈ s, ∀ b, ev p (divTensor m T b) = 0) :
    ∃ c : ℝ, ∀ p ∈ s, L p = c := by
  obtain ⟨f, hf, hEq⟩ := chart_equation_of_small_ball_limit hd hBalls
  obtain ⟨c, hc⟩ := cosmologicalTerm_constant_on_chart hs hconn ⟨hEq, hBianchi, hConserved⟩
  exact ⟨c, fun p hp => (hf p hp).symm.trans (hc p hp)⟩

/-- Bianchi-hypothesis-free corollary of `cosmologicalTerm_constant_on_chart_of_small_ball_limit`:
discharges contracted Bianchi via `CosmologicalFieldOn.ofSecondBianchi`. -/
theorem cosmologicalTerm_constant_on_chart_of_small_ball_limit_ofSecondBianchi (hd : 2 ≤ d)
    {s : Set (Vec d)} {m : Metric d} {T : Tensor d} {α : ℝ} {L : Vec d → ℝ}
    (hs : IsOpen s) (hconn : IsPreconnected s) (hBalls : SmallBallStationarityOn s m T α L)
    (hConserved : ∀ p ∈ s, ∀ b, ev p (divTensor m T b) = 0) :
    ∃ c : ℝ, ∀ p ∈ s, L p = c := by
  obtain ⟨f, hf, hEq⟩ := chart_equation_of_small_ball_limit hd hBalls
  obtain ⟨c, hc⟩ :=
    cosmologicalTerm_constant_on_chart hs hconn (CosmologicalFieldOn.ofSecondBianchi hEq hConserved)
  exact ⟨c, fun p hp => (hf p hp).symm.trans (hc p hp)⟩

/-- A global coefficient agreeing locally with solutions on connected open
coordinate charts is constant across points of a connected spacetime. The
chart data must represent the same field `Λ` on overlaps. -/
theorem cosmologicalTerm_constant_on_spacetime {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (Λ : M → ℝ) (α : ℝ)
    (hcharts : ∀ x : M, ∃ (e : OpenPartialHomeomorph M (Vec d)) (m : Metric d)
      (T : Tensor d) (f : Scalar d), x ∈ e.source ∧ IsPreconnected e.target ∧
        (∀ y ∈ e.source, Λ y = ev (e y) f) ∧ CosmologicalFieldOn e.target m T f α) :
    ∃ c : ℝ, ∀ x, Λ x = c := by
  have hlocal : IsLocallyConstant Λ := by
    apply (IsLocallyConstant.iff_eventually_eq Λ).mpr
    intro x
    obtain ⟨e, m, T, f, hx, hc, hΛ, hfield⟩ := hcharts x
    obtain ⟨c, hc⟩ := cosmologicalTerm_constant_on_chart e.open_target hc hfield
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [hΛ y hy, hΛ x hx, hc _ (e.map_source hy), hc _ (e.map_source hx)]
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact ⟨Λ x, fun y => hlocal.apply_eq_of_preconnectedSpace y x⟩

/-- Bianchi-hypothesis-free corollary of `cosmologicalTerm_constant_on_spacetime`:
each chart only supplies the field equation and stress conservation, with contracted
Bianchi discharged via `CosmologicalFieldOn.ofSecondBianchi`. -/
theorem cosmologicalTerm_constant_on_spacetime_ofSecondBianchi
    {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (Λ : M → ℝ) (α : ℝ)
    (hcharts : ∀ x : M, ∃ (e : OpenPartialHomeomorph M (Vec d)) (m : Metric d)
      (T : Tensor d) (f : Scalar d), x ∈ e.source ∧ IsPreconnected e.target ∧
        (∀ y ∈ e.source, Λ y = ev (e y) f) ∧
        (∀ p ∈ e.target, ∀ a b,
          ev p ((Curvature.einsteinTrace m + f • m.g) a b) = ev p ((C (d := d) α • T) a b)) ∧
        (∀ p ∈ e.target, ∀ b, ev p (divTensor m T b) = 0)) :
    ∃ c : ℝ, ∀ x, Λ x = c :=
  cosmologicalTerm_constant_on_spacetime Λ α fun x => by
    obtain ⟨e, m, T, f, hx, hc, hΛ, hEq, hCons⟩ := hcharts x
    exact ⟨e, m, T, f, hx, hc, hΛ, CosmologicalFieldOn.ofSecondBianchi hEq hCons⟩

/-- A constant variation term makes the ball reference curvature constant
once `λ + α X` is constant. For the sign in printed eq. (24), use `-α`. -/
theorem referenceCurvature_constant_of_constant_variation {M : Type*} {reference X : M → ℝ}
    {α X₀ : ℝ} (hX : ∀ x, X x = X₀) (hΛ : ∃ c : ℝ, ∀ x, reference x + α * X x = c) :
    ∃ c : ℝ, ∀ x, reference x = c := by
  obtain ⟨c, hc⟩ := hΛ
  refine ⟨c - α * X₀, fun x => eq_sub_of_add_eq ?_⟩
  simpa only [hX x] using hc x

end
end CosmologicalField

end Unification.EntanglementEquilibrium

/-! ### Foundation audit -/

#print axioms Unification.EntanglementEquilibrium.isRestFrame_time_of_pos
#print axioms Unification.EntanglementEquilibrium.symm_eq_zero_of_restFrame_vanish
#print axioms Unification.EntanglementEquilibrium.symm_eq_neg_smul_minkowski_of_restFrame_const
#print axioms Unification.EntanglementEquilibrium.symm_eq_zero_of_timelike_vanish
#print axioms Unification.EntanglementEquilibrium.symm_eq_neg_smul_minkowski_of_timelike_const
#print axioms Unification.EntanglementEquilibrium.exists_nonzero_symm_vanishing_on_one_restFrame
#print axioms Unification.EntanglementEquilibrium.einstein_of_restFrame_contractions
#print axioms Unification.EntanglementEquilibrium.entanglement_matches_jacobson
#print axioms Unification.EntanglementEquilibrium.eight_pi_newtonG_eq_jacobson_coupling
#print axioms Unification.EntanglementEquilibrium.couplingConstant_eq_eight_pi_newtonG
#print axioms Unification.EntanglementEquilibrium.couplingConstant_eq_jacobson
#print axioms Unification.EntanglementEquilibrium.newtonG_eq_jacobson
#print axioms Unification.EntanglementEquilibrium.CosmologicalFieldOn.ofSecondBianchi
#print axioms Unification.EntanglementEquilibrium.einstein_of_small_ball_limit
#print axioms Unification.EntanglementEquilibrium.chart_equation_of_small_ball_limit
#print axioms Unification.EntanglementEquilibrium.cosmologicalTerm_partial_eq_stress_divergence
#print axioms Unification.EntanglementEquilibrium.cosmologicalTerm_partial_eq_stress_divergence_ofSecondBianchi
#print axioms Unification.EntanglementEquilibrium.cosmologicalTerm_partial_eq_stress_divergence_normal
#print axioms Unification.EntanglementEquilibrium.cosmologicalTerm_partial_eq_zero
#print axioms Unification.EntanglementEquilibrium.cosmologicalTerm_constant_on_chart
#print axioms Unification.EntanglementEquilibrium.cosmologicalTerm_constant_on_chart_of_small_ball_limit
#print axioms Unification.EntanglementEquilibrium.cosmologicalTerm_constant_on_chart_of_small_ball_limit_ofSecondBianchi
#print axioms Unification.EntanglementEquilibrium.cosmologicalTerm_constant_on_spacetime
#print axioms Unification.EntanglementEquilibrium.cosmologicalTerm_constant_on_spacetime_ofSecondBianchi
#print axioms Unification.EntanglementEquilibrium.referenceCurvature_constant_of_constant_variation
