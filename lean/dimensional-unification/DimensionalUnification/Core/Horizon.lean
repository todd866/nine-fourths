import Mathlib

/-!
# Core 2 of 3: heat through a horizon and Einstein's equation

Jacobson's argument (1995): the Clausius relation `δQ = T_U η δA` along every null direction holds exactly when Einstein's
equation does, with one `Λ` and with `G = 1/(4ħη)` (`clausius_iff_einstein_standard`). `SpacetimeHorizonField` lists what it
takes from geometry and field theory.
-/

namespace DimensionalUnification.S6

open Matrix


def minkowskiMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i : Fin d => if i.val = 0 then (-1 : ℝ) else 1)

def minkowskiForm {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  x ⬝ᵥ (minkowskiMatrix d *ᵥ y)

def minkowskiTrace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (minkowskiMatrix d * A).trace

def IsNull {d : ℕ} (k : Fin d → ℝ) : Prop :=
  minkowskiForm k k = 0 ∧ k ≠ 0

def basisVec {d : ℕ} (i : Fin d) : Fin d → ℝ := Pi.single i (1 : ℝ)

theorem minkowskiMatrix_isSymm (d : ℕ) : (minkowskiMatrix d).IsSymm :=
  Matrix.isSymm_diagonal _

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
    rw [hzz, hii, hzi, hs]; ring
  · intro hzero
    have hz := congrFun hzero z
    simp [basisVec, z, hiz.symm] at hz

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
    rw [hzz, hii, hjj, hzi, hzj, hij']; ring
  · intro hzero
    have hz := congrFun hzero z
    simp [basisVec, z, hiz.symm, hjz.symm] at hz

/-- **Null-cone characterization lemma (dimension `d ≥ 3`):** any symmetric matrix vanishing on
all Minkowski null vectors is a unique scalar multiple of `minkowskiMatrix d`. -/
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
    · have hiz : i = z := Fin.ext hi; subst hiz
      by_cases hj : j.val = 0
      · have hjz : j = z := Fin.ext hj; subst hjz; simp [z]
      · have hne : z ≠ j := fun h => hj (congrArg Fin.val h.symm)
        rw [Matrix.diagonal_apply_ne _ hne, mul_zero]; exact (hdiag_and_tz j hj).2
    · by_cases hj : j.val = 0
      · have hjz : j = z := Fin.ext hj; subst hjz
        have hne : i ≠ z := fun h => hi (congrArg Fin.val h)
        rw [Matrix.diagonal_apply_ne _ hne, mul_zero]
        have hsym : A i z = A z i := congrFun (congrFun hSymm.eq z) i
        rw [hsym]; exact (hdiag_and_tz i hi).2
      · by_cases hij : i = j
        · subst hij; simp [hi, (hdiag_and_tz i hi).1]
        · rw [Matrix.diagonal_apply_ne _ hij, mul_zero]; exact hspatial_off i j hi hj hij
  · intro f hf
    have hzz := congrFun (congrFun hf z) z
    simp [minkowskiMatrix, z] at hzz; linarith

noncomputable def couplingConstant (ħ η : ℝ) : ℝ := 2 * Real.pi / (ħ * η)
noncomputable def newtonG (ħ η : ℝ) : ℝ := 1 / (4 * ħ * η)

theorem couplingConstant_eq_eight_pi_newtonG (ħ η : ℝ) :
    couplingConstant ħ η = 8 * Real.pi * newtonG ħ η := by
  unfold couplingConstant newtonG
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, one_mul]
  norm_num; ring

structure HorizonGeometry (d : ℕ) where
  T : Matrix (Fin d) (Fin d) ℝ
  R : Matrix (Fin d) (Fin d) ℝ
  T_symm : T.IsSymm
  R_symm : R.IsSymm
  η : ℝ
  η_pos : 0 < η
  ħ : ℝ
  ħ_pos : 0 < ħ
  κ : ℝ
  κ_pos : 0 < κ
  c : ℝ
  c_pos : 0 < c
  deltaQ : (Fin d → ℝ) → ℝ
  deltaA : (Fin d → ℝ) → ℝ
  TU : ℝ
  heat_flux : ∀ k : Fin d → ℝ, IsNull k → deltaQ k = (κ * c) * (k ⬝ᵥ (T *ᵥ k))
  unruh_temp : TU = ħ * κ / (2 * Real.pi)
  raychaudhuri_area : ∀ k : Fin d → ℝ, IsNull k → deltaA k = c * (k ⬝ᵥ (R *ᵥ k))

structure HorizonThermo (d : ℕ) extends HorizonGeometry d where
  clausius : ∀ k : Fin d → ℝ, IsNull k → deltaQ k = TU * η * deltaA k

theorem jacobson_pointwise {d : ℕ} (hd : 3 ≤ d) (H : HorizonThermo d) :
    ∃! f : ℝ, couplingConstant H.ħ H.η • H.T = H.R + f • minkowskiMatrix d := by
  let α : ℝ := couplingConstant H.ħ H.η
  have hħ : H.ħ ≠ 0 := ne_of_gt H.ħ_pos
  have hη : H.η ≠ 0 := ne_of_gt H.η_pos
  have hκ : H.κ ≠ 0 := ne_of_gt H.κ_pos
  have hc : H.c ≠ 0 := ne_of_gt H.c_pos
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hSymm : (α • H.T - H.R).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, H.T_symm.eq, H.R_symm.eq]
  have hNull : ∀ k : Fin d → ℝ, IsNull k → k ⬝ᵥ ((α • H.T - H.R) *ᵥ k) = 0 := by
    intro k hk
    have hrel : (H.κ * H.c) * (k ⬝ᵥ (H.T *ᵥ k)) =
        (H.ħ * H.κ / (2 * Real.pi)) * H.η * (H.c * (k ⬝ᵥ (H.R *ᵥ k))) := by
      calc
        (H.κ * H.c) * (k ⬝ᵥ (H.T *ᵥ k)) = H.deltaQ k := (H.heat_flux k hk).symm
        _ = H.TU * H.η * H.deltaA k := H.clausius k hk
        _ = (H.ħ * H.κ / (2 * Real.pi)) * H.η * (H.c * (k ⬝ᵥ (H.R *ᵥ k))) := by
          rw [H.unruh_temp, H.raychaudhuri_area k hk]
    have hmatch : α * (k ⬝ᵥ (H.T *ᵥ k)) = k ⬝ᵥ (H.R *ᵥ k) := by
      dsimp only [α, couplingConstant]
      field_simp [hpi, hκ, hc] at hrel
      field_simp [hħ, hη]
      linarith
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hmatch, sub_self]
  obtain ⟨f, hf, huniq⟩ := symm_eq_smul_minkowski_of_null_vanish hd (α • H.T - H.R) hSymm hNull
  exact ⟨f, eq_add_of_sub_eq' hf, fun f' hf' => huniq f' (sub_eq_of_eq_add' hf')⟩

/-- What the gravity step takes from geometry: the stress tensor and the Ricci tensor in a frame at each point, and one
identity that joins them. -/
structure SpacetimeDiffGeom (M : Type*) (d : ℕ) where
  T : M → Matrix (Fin d) (Fin d) ℝ
  R : M → Matrix (Fin d) (Fin d) ℝ
  /-- Conservation of `T` with the Bianchi identity, in the only form that is used: if `α T - R` is a multiple `f` of the
  metric at every point, then `f + ½ tr R` is one constant. -/
  bianchi : ∀ (α : ℝ) (f : M → ℝ), (∀ x, α • T x = R x + f x • minkowskiMatrix d) →
    ∃ Λ : ℝ, ∀ x, f x + (1 / 2 : ℝ) * minkowskiTrace (R x) = Λ

theorem einstein_of_proportional_and_bianchi {M : Type*} {d : ℕ}
    (S : SpacetimeDiffGeom M d) (α : ℝ) (f : M → ℝ)
    (hEq : ∀ x : M, α • S.T x = S.R x + f x • minkowskiMatrix d) :
    ∃ Λ : ℝ, ∀ x : M,
      S.R x - ((1 / 2 : ℝ) * minkowskiTrace (S.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = α • S.T x := by
  obtain ⟨Λ, hΛ⟩ := S.bianchi α f hEq
  refine ⟨Λ, fun x => ?_⟩
  have hfx : f x = -((1 / 2 : ℝ) * minkowskiTrace (S.R x)) + Λ := by linarith [hΛ x]
  rw [hEq x, hfx, add_smul, neg_smul, sub_eq_add_neg, add_assoc]

structure SpacetimeHorizonField (M : Type*) (d : ℕ) extends SpacetimeDiffGeom M d where
  η : ℝ
  η_pos : 0 < η
  ħ : ℝ
  ħ_pos : 0 < ħ
  c : ℝ
  c_pos : 0 < c
  horizon : M → HorizonGeometry d
  horizon_T : ∀ x : M, (horizon x).T = T x
  horizon_R : ∀ x : M, (horizon x).R = R x
  horizon_η : ∀ x : M, (horizon x).η = η
  horizon_ħ : ∀ x : M, (horizon x).ħ = ħ
  horizon_c : ∀ x : M, (horizon x).c = c

theorem jacobson_einstein_equation {M : Type*} {d : ℕ} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d)
    (hClausius : ∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k) :
    ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  have hPoint : ∀ x : M,
      ∃ f : ℝ, couplingConstant F.ħ F.η • F.T x = F.R x + f • minkowskiMatrix d := by
    intro x
    let Hx : HorizonThermo d :=
      { toHorizonGeometry := F.horizon x
        clausius := fun k hk => by rw [F.horizon_η x]; exact hClausius x k hk }
    obtain ⟨f, hf, _⟩ := jacobson_pointwise hd Hx
    refine ⟨f, ?_⟩
    rwa [F.horizon_ħ x, F.horizon_η x, F.horizon_T x, F.horizon_R x] at hf
  choose f hf using hPoint
  exact einstein_of_proportional_and_bianchi F.toSpacetimeDiffGeom (couplingConstant F.ħ F.η) f hf

theorem clausius_of_einstein_field {M : Type*} {d : ℕ}
    (F : SpacetimeHorizonField M d)
    (hEin : ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x) :
    ∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k := by
  obtain ⟨Λ, hΛ⟩ := hEin
  intro x k hk
  have hħ : (F.horizon x).ħ ≠ 0 := ne_of_gt (F.horizon x).ħ_pos
  have hη : (F.horizon x).η ≠ 0 := ne_of_gt (F.horizon x).η_pos
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hf : couplingConstant (F.horizon x).ħ (F.horizon x).η • (F.horizon x).T =
      (F.horizon x).R + (-(1 / 2 : ℝ) * minkowskiTrace (F.horizon x).R + Λ) • minkowskiMatrix d := by
    have hx := hΛ x
    rw [← F.horizon_R x, ← F.horizon_T x, ← F.horizon_ħ x, ← F.horizon_η x] at hx
    rw [← hx, add_smul, neg_mul, neg_smul, sub_eq_add_neg, add_assoc]
  have hquad : couplingConstant (F.horizon x).ħ (F.horizon x).η *
      (k ⬝ᵥ ((F.horizon x).T *ᵥ k)) = k ⬝ᵥ ((F.horizon x).R *ᵥ k) := by
    have hmul := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => k ⬝ᵥ (A *ᵥ k)) hf
    have hnull : k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 := hk.1
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hnull, mul_zero, add_zero] at hmul
    exact hmul
  rw [← F.horizon_η x, (F.horizon x).heat_flux k hk, (F.horizon x).unruh_temp,
    (F.horizon x).raychaudhuri_area k hk, ← hquad]
  unfold couplingConstant
  field_simp [hħ, hη, hpi]

/-- **Master thermodynamic gravity equivalence (`Clausius ⇔ Einstein`, `G_N = 1/(4ħη)`).** -/
theorem clausius_iff_einstein_standard {M : Type*} {d : ℕ} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d) :
    (∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k) ↔
      (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = (8 * Real.pi * newtonG F.ħ F.η) • F.T x) := by
  simpa only [couplingConstant_eq_eight_pi_newtonG] using
    (⟨jacobson_einstein_equation hd F, clausius_of_einstein_field F⟩ :
      (∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
        (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k) ↔
        (∃ Λ : ℝ, ∀ x : M,
          F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
            Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x))

end DimensionalUnification.S6
