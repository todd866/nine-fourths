import Unification.RegistrationHeat.ContactField
import Unification.RegistrationHeat.ThermalClock

/-!
# Conformal geometry from a feedback-selected contact array

All tests use one fixed four-dimensional conformal chart class. Individual
coupling rows can have spatial components. The condition on their combined
quadratic form is necessary and sufficient on the entire null cone.
-/

namespace Unification.RegistrationCore.ThermalDigits.ContactGeometry

open Geometry Geometry.ConformalTime Response Jacobson Matrix Filter Topology
open InfiniteLadder ContactField Conformal

noncomputable section

def ray : Vec 4 := (1 : ℝ) • basisVec 0 + (1 : ℝ) • basisVec 1

theorem light : IsNull ray :=
  isNull_time_add_space (by decide : 3 ≤ 4) 1 (by decide) 1 (by norm_num)

theorem normalized : ray 0 = 1 := by simp [ray,basisVec]

variable {n : ℕ} (C : Design 4 n)

def form := (modes C).form (modes C).entropyWeight

def power := ray ⬝ᵥ (form C *ᵥ ray)

def Balanced : Prop :=
  ∃ b : ℝ, form C = b • minkowskiMatrix 4 + power C • e00 4

theorem nonneg : 0 ≤ power C := by
  rw [power,form,ArrayData.quadratic]
  exact Finset.sum_nonneg fun i _ => mul_nonneg ((modes C).positive_weight i).le (sq_nonneg _)

theorem cone :
    Balanced C ↔ ∀ k : Vec 4, IsNull k → k ⬝ᵥ (form C *ᵥ k) = power C * k 0 ^ 2 := by
  constructor
  · rintro ⟨b,e⟩ k h
    rw [e,quad_comb,h.1,mul_zero,zero_add]
  · intro test
    have sym : (form C - power C • e00 4).IsSymm := by
      have s : (e00 4).IsSymm := by
        ext i j
        simp [e00,mul_comm]
      exact ((modes C).symmetric _).sub (s.smul _)
    have z (k : Vec 4) (h : IsNull k) :
        k ⬝ᵥ ((form C - power C • e00 4) *ᵥ k) = 0 := by
      have a := quad_comb 0 (power C) k
      simp only [zero_smul,zero_add,zero_mul] at a
      rw [Matrix.sub_mulVec,dotProduct_sub,test k h,a,sub_self]
    obtain ⟨b,e,_⟩ := symm_eq_smul_minkowski_of_null_vanish (by decide : 3 ≤ 4) _ sym z
    exact ⟨b,sub_eq_iff_eq_add.mp e⟩

variable (start : Fin n → LadderState ℕ) {depth : ℝ → ℕ}

def Fits (depth : ℝ → ℕ) (η c : ℝ) (f : Profile) :=
  ∀ x k : Vec 4, IsNull k →
    Tendsto (arraySignal (modes C) start C.extra depth (Conformal.probe f x k))
      (𝓝[≠] 0) (𝓝 (η * area c f x k))

theorem measured (deep : Tendsto depth (𝓝[≠] 0) atTop) (f : Profile) (x k : Vec 4) :
    Tendsto (arraySignal (modes C) start C.extra depth (Conformal.probe f x k))
      (𝓝[≠] 0) (𝓝 (Real.exp (-2*f.1 (x 0)) * (k ⬝ᵥ (form C *ᵥ k)))) := by
  rw [(settled (modes C) start C.extra (fun _ => 0)
    (design_limit C (fun _ => 0)) depth _).1]
  have e := direct_limit (modes C) start deep (Conformal.probe f x k)
  rw [Conformal.probe,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← Real.exp_add,
    show -f.1 (x 0) + -f.1 (x 0) = -2*f.1 (x 0) by ring] at e
  exact e

def rate (η c : ℝ) := Real.sqrt (power C / (2 * η * c))

variable {η c : ℝ}

theorem square (he : 0 < η) (hc : 0 < c) : 2*η*c*rate C η c ^ 2 = power C := by
  rw [rate,Real.sq_sqrt (div_nonneg (nonneg C) (by positivity))]
  field_simp

theorem criterion (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (f : Profile) :
    Fits C start depth η c f ↔ Balanced C ∧ Affine.Solves f (rate C η c) := by
  constructor
  · intro h
    have eq (t : ℝ) (k : Vec 4) (hk : IsNull k) :
        k ⬝ᵥ (form C *ᵥ k) = 2*η*c*(f.d1.1 t ^ 2 - f.d1.d1.1 t)*k 0 ^ 2 := by
      have e := tendsto_nhds_unique (measured C start deep f (fun _ => t) k)
        (h (fun _ => t) k hk)
      rw [focus _ _ _ _ hk] at e
      apply mul_left_cancel₀ (Real.exp_pos (-2*f.1 t)).ne'
      linear_combination e
    have all (t : ℝ) : power C = 2*η*c*(f.d1.1 t ^ 2 - f.d1.d1.1 t) := by
      simpa only [power,normalized,one_pow,mul_one] using eq t ray light
    constructor
    · exact (cone C).mpr fun k hk => by rw [eq 0 k hk,← all]
    · intro t
      apply mul_left_cancel₀ (show 2*η*c ≠ 0 by positivity)
      rw [square C he hc,← all]
  · rintro ⟨h,ode⟩ x k hk
    have a := measured C start deep f x k
    rw [(cone C).mp h k hk,← square C he hc] at a
    rw [focus _ _ _ _ hk,ode]
    convert a using 2
    ring


theorem select (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (active : 0 < power C) (f : Profile) (init : f.1 0 = 0) :
    (Fits C start depth η c f ∧ ∃ R, Affine.OnRay f R ∧ Affine.Endless R) ↔
      Balanced C ∧ f = linear (rate C η c) := by
  have ha : 0 < rate C η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  rw [criterion C start deep he hc f]
  constructor
  · rintro ⟨⟨b,ode⟩,e⟩
    exact ⟨b,(Affine.selection f ha ode init).mp e⟩
  · rintro ⟨b,rfl⟩
    have ode : Affine.Solves (linear (rate C η c)) (rate C η c) := by
      intro t
      rw [first,second,sub_zero]
    exact ⟨⟨b,ode⟩,(Affine.selection _ ha ode init).mpr rfl⟩

def fluid (c a t : ℝ) :=
  (modes C).temperature * (Real.exp (-2*(a*t)) * power C) / ((modes C).κ * c)

/-- Choose the zero cosmological constant pressure. Null flux alone
leaves the coefficient of the metric undetermined. -/
def source (c a : ℝ) (x : Vec 4) :=
  (0 - fluid C c a (x 0)/2) • minkowskiMatrix 4 + fluid C c a (x 0) • e00 4

theorem flux_limit (deep : Tendsto depth (𝓝[≠] 0) atTop) (b : Balanced C)
    (hc : 0 < c) (a : ℝ) (x k : Vec 4) (hk : IsNull k) :
    Tendsto (arrayFlux (modes C) start C.extra depth (Conformal.probe (linear a) x k))
      (𝓝[≠] 0) (𝓝 (((modes C).κ * c) * (k ⬝ᵥ (source C c a x *ᵥ k)))) := by
  rw [(settled (modes C) start C.extra (fun _ => 0)
    (design_limit C (fun _ => 0)) depth _).2, direct_energy]
  have e := ContactField.energy_limit (modes C) start deep (Conformal.probe (linear a) x k)
  rw [ArrayData.first_law,Conformal.probe,Matrix.mulVec_smul,dotProduct_smul,
    smul_dotProduct,smul_eq_mul,smul_eq_mul,← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,
    show -(linear a).1 (x 0) + -(linear a).1 (x 0) = -2*(a*x 0) by simp [linear]; ring,
    ← form, (cone C).mp b k hk] at e
  rw [Conformal.probe,source,quad_comb,hk.1,mul_zero,zero_add,fluid]
  convert e using 2
  have := (modes C).kp
  field_simp

theorem field_eq (he : 0 < η) (hc : 0 < c) (x : Vec 4) :
    einsteinL (linear (rate C η c)) 0 x =
      couplingConstant (modes C).ħ η • source C c (rate C η c) x := by
  have link : couplingConstant (modes C).ħ η * fluid C c (rate C η c) (x 0) =
      2 * Real.exp (-2 * (rate C η c * x 0)) * rate C η c ^ 2 := by
    rw [fluid,couplingConstant,ArrayData.temperature,← square C he hc]
    have := (modes C).hp
    have := (modes C).kp
    field_simp
  rw [einsteinL,einstein_eq,first,second,source,smul_add,smul_smul,smul_smul]
  simp only [linear]
  norm_num at link
  congr 2
  · norm_num
    linear_combination -link / 2
  · norm_num
    linear_combination -link

def isotropic (r : ℕ) : Design 4 4 where
  ħ := 1
  κ := 1
  hp := one_pos
  kp := one_pos
  extra _ := r
  row i := basisVec i

theorem spatial (r : ℕ) : ¬ Temporal (modes (isotropic r)) := by
  intro h
  have e := h 1 ray
  change basisVec 1 ⬝ᵥ ray = basisVec (1 : Fin 4) 0 * ray 0 at e
  simp [basisVec,Pi.single_apply,dotProduct,ray] at e

theorem example_array (r : ℕ) : Balanced (isotropic r) ∧ 0 < power (isotropic r) := by
  let w := (modes (isotropic r)).entropyWeight 0
  have q (k : Vec 4) (hk : IsNull k) :
      k ⬝ᵥ (form (isotropic r) *ᵥ k) = 2*w*k 0 ^ 2 := by
    have row (i : Fin 4) : (modes (isotropic r)).row i ⬝ᵥ k = k i := by
      change basisVec i ⬝ᵥ k = _
      simp [basisVec,Pi.single_apply,dotProduct]
    have wt (i : Fin 4) : (modes (isotropic r)).entropyWeight i = w := by rfl
    have e := hk.1
    simp [minkowskiForm,minkowskiMatrix,Matrix.mulVec_diagonal,dotProduct,Fin.sum_univ_succ] at e
    rw [form,ArrayData.quadratic]
    simp [row,wt,Fin.sum_univ_succ]
    linear_combination w * e
  have p : power (isotropic r) = 2*w := by
    simpa only [power,normalized,one_pow,mul_one] using q ray light
  refine ⟨(cone _).mpr (fun k hk => by rw [q k hk,p]),?_⟩
  rw [p]
  exact mul_pos (by norm_num) ((modes (isotropic r)).positive_weight 0)

theorem realization (deep : Tendsto depth (𝓝[≠] 0) atTop) (b : Balanced C)
    (he : 0 < η) (hc : 0 < c) :
    let a := rate C η c
    Fits C start depth η c (linear a) ∧
    (∀ x k : Vec 4, IsNull k →
      Tendsto (arrayFlux (modes C) start C.extra depth (Conformal.probe (linear a) x k))
        (𝓝[≠] 0) (𝓝 (((modes C).κ * c) * (k ⬝ᵥ (source C c a x *ᵥ k))))) ∧
    ∀ x : Vec 4, einsteinL (linear a) 0 x =
      couplingConstant (modes C).ħ η • source C c a x := by
  intro a
  refine ⟨(criterion C start deep he hc _).mpr ⟨b,?_⟩,
    flux_limit C start deep b hc a, field_eq C he hc⟩
  intro t
  rw [first,second,sub_zero]

/-- Test a candidate frame tensor against the actual settled energy signal. -/
def ReadsFlux (depth : ℝ → ℕ) (c a : ℝ) (T : Vec 4 → Matrix (Fin 4) (Fin 4) ℝ) :=
  ∀ x k : Vec 4, IsNull k →
    Tendsto (arrayFlux (modes C) start C.extra depth (Conformal.probe (linear a) x k))
      (𝓝[≠] 0) (𝓝 (((modes C).κ * c) * (k ⬝ᵥ (T x *ᵥ k))))

variable (T : Vec 4 → Matrix (Fin 4) (Fin 4) ℝ)

theorem ambiguity (deep : Tendsto depth (𝓝[≠] 0) atTop) (b : Balanced C)
    (hc : 0 < c) (a : ℝ) (sym : ∀ x, (T x).IsSymm) :
    ReadsFlux C start depth c a T ↔
      ∀ x, ∃ z : ℝ, T x = source C c a x + z • minkowskiMatrix 4 := by
  constructor
  · intro test x
    have s : (source C c a x).IsSymm := by
      have m : (minkowskiMatrix 4).IsSymm := by
        unfold Matrix.IsSymm minkowskiMatrix
        simp
      have u : (e00 4).IsSymm := by
        ext i j
        simp [e00,mul_comm]
      exact (m.smul _).add (u.smul _)
    have vanish (k : Vec 4) (hk : IsNull k) :
        k ⬝ᵥ ((T x - source C c a x) *ᵥ k) = 0 := by
      rw [Matrix.sub_mulVec,dotProduct_sub,sub_eq_zero]
      exact mul_left_cancel₀ (mul_pos (modes C).kp hc).ne'
        (tendsto_nhds_unique (test x k hk) (flux_limit C start deep b hc a x k hk))
    obtain ⟨z,e,_⟩ := symm_eq_smul_minkowski_of_null_vanish (by decide : 3 ≤ 4)
      _ ((sym x).sub s) vanish
    exact ⟨z,by rw [sub_eq_iff_eq_add.mp e,add_comm]⟩
  · intro h x k hk
    obtain ⟨z,e⟩ := h x
    rw [e,Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec,dotProduct_smul,
      ← minkowskiForm,hk.1,smul_zero,add_zero]
    exact flux_limit C start deep b hc a x k hk

/-- Continuity along chart lines. For a flux-compatible symmetric source,
enthalpy is spatially uniform. This asks for zero spatial density gradient
(equivalently zero spatial pressure gradient) and the fluid energy equation
in the time direction, combined in the derivative along each line. -/
def Continuity (c a : ℝ) (S : Vec 4 → Matrix (Fin 4) (Fin 4) ℝ) :=
  ∀ (x v : Vec 4) (t : ℝ), HasDerivAt (fun u : ℝ => S (x + u • v) 0 0)
    (-3 * a * fluid C c a ((x + t • v) 0) * v 0) t

theorem shifted_density (c a z : ℝ) (x : Vec 4) :
    (source C c a x + z • minkowskiMatrix 4) 0 0 =
      fluid C c a (x 0) * (3/2) - z := by
  simp [source,minkowskiMatrix,e00,ConformalFRW.δ]
  ring

theorem shifted_continuity (c a z : ℝ) :
    Continuity C c a (fun x => source C c a x + z • minkowskiMatrix 4) := by
  intro x v t
  simp only [shifted_density,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have line := ((hasDerivAt_id' t).mul_const (v 0)).const_add (x 0)
  have e := ((((line.const_mul a).const_mul (-2)).exp.mul_const
    (power C)).const_mul (modes C).temperature).div_const ((modes C).κ * c)
  unfold fluid
  convert (e.mul_const (3/2)).sub_const z using 1
  ring

theorem conserved_shift (deep : Tendsto depth (𝓝[≠] 0) atTop) (b : Balanced C)
    (hc : 0 < c) (a : ℝ) (sym : ∀ x, (T x).IsSymm) :
    ReadsFlux C start depth c a T ∧ Continuity C c a T ↔
      ∃ z : ℝ, ∀ x, T x = source C c a x + z • minkowskiMatrix 4 := by
  rw [ambiguity C start T deep b hc a sym]
  constructor
  · rintro ⟨h,cons⟩
    choose z hz using h
    refine ⟨z 0,fun x => ?_⟩
    have d (t : ℝ) : HasDerivAt (fun u : ℝ => z (u • x)) 0 t := by
      have diff := (shifted_continuity C c a 0 0 x t).sub (cons 0 x t)
      simp only [hz,shifted_density,zero_add,sub_zero,sub_self] at diff
      convert diff using 1
      funext u
      simp
    have eq := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
      (fun t => (d t).deriv) 1 0
    simp only [one_smul,zero_smul] at eq
    rw [hz,eq]
  · rintro ⟨z,h⟩
    exact ⟨fun x => ⟨z,h x⟩, (funext h).symm ▸ shifted_continuity C c a z⟩

/-- The full source fixes a unique cosmological constant. Different
sources agreeing on all null fluxes can still give different constants. -/
theorem reconstruction (deep : Tendsto depth (𝓝[≠] 0) atTop) (b : Balanced C)
    (he : 0 < η) (hc : 0 < c) (sym : ∀ x, (T x).IsSymm) :
    ReadsFlux C start depth c (rate C η c) T ∧ Continuity C c (rate C η c) T ↔
      ∃! Λ : ℝ, ∀ x : Vec 4, einsteinL (linear (rate C η c)) Λ x =
        couplingConstant (modes C).ħ η • T x := by
  let α := couplingConstant (modes C).ħ η
  have pos : 0 < α := div_pos (by positivity) (mul_pos (modes C).hp he)
  have shift (x : Vec 4) (Λ : ℝ) :
      einsteinL (linear (rate C η c)) Λ x =
        α • source C c (rate C η c) x + Λ • minkowskiMatrix 4 := by
    unfold α
    rw [← field_eq C he hc,einsteinL,einsteinL,zero_smul,add_zero]
  rw [conserved_shift C start T deep b hc _ sym]
  constructor
  · rintro ⟨z,h⟩
    have sol (x : Vec 4) : einsteinL (linear (rate C η c)) (α*z) x = α • T x := by
      rw [shift,h,smul_add,smul_smul]
    refine ⟨α*z,sol,?_⟩
    intro Λ e
    have same := (e 0).trans (sol 0).symm
    rw [shift,shift,add_right_inj] at same
    simpa [minkowskiMatrix] using congrArg (fun M => M 0 0) same
  · rintro ⟨Λ,h,_⟩
    refine ⟨Λ / α,fun x => ?_⟩
    have e := h x
    rw [shift] at e
    apply smul_right_injective _ pos.ne'
    dsimp only
    rw [smul_add,smul_smul,mul_div_cancel₀ _ pos.ne']
    exact e.symm

/-- One density value at any event resolves the constant left by null fluxes. -/
theorem calibrated (deep : Tendsto depth (𝓝[≠] 0) atTop) (b : Balanced C)
    (hc : 0 < c) (a : ℝ) (sym : ∀ x, (T x).IsSymm) (y : Vec 4) (ρ : ℝ) :
    (ReadsFlux C start depth c a T ∧ Continuity C c a T) ∧ T y 0 0 = ρ ↔
      ∀ x, T x = source C c a x +
        (fluid C c a (y 0) * (3/2) - ρ) • minkowskiMatrix 4 := by
  rw [conserved_shift C start T deep b hc a sym]
  constructor
  · rintro ⟨⟨z,e⟩,h⟩ x
    rw [e,shifted_density] at h
    rw [e,← h,sub_sub_cancel]
  · intro h
    refine ⟨⟨_,h⟩,?_⟩
    rw [h,shifted_density,sub_sub_cancel]

/-- Joint test on a candidate profile and tensor. The oriented clock
condition supplies the branch. Continuity uses the initial slope. -/
theorem joint (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (active : 0 < power C) (f : Profile) (init : f.1 0 = 0)
    (sym : ∀ x, (T x).IsSymm) :
    ((Fits C start depth η c f ∧ ∃ R, Affine.OnRay f R ∧ Affine.Endless R) ∧
      (∀ x k : Vec 4, IsNull k →
        Tendsto (arrayFlux (modes C) start C.extra depth (Conformal.probe f x k))
          (𝓝[≠] 0) (𝓝 (((modes C).κ * c) * (k ⬝ᵥ (T x *ᵥ k))))) ∧
      Continuity C c (f.d1.1 0) T) ↔
    (Balanced C ∧ f = linear (rate C η c)) ∧
      ∃! Λ : ℝ, ∀ x : Vec 4, einsteinL f Λ x =
        couplingConstant (modes C).ħ η • T x := by
  rw [select C start deep he hc active f init]
  constructor
  · rintro ⟨⟨b,rfl⟩,h⟩
    rw [first] at h
    exact ⟨⟨b,rfl⟩,(reconstruction C start T deep b he hc sym).mp h⟩
  · rintro ⟨⟨b,rfl⟩,h⟩
    rw [first]
    exact ⟨⟨b,rfl⟩,(reconstruction C start T deep b he hc sym).mpr h⟩

/-- Common normalization of the quadratic energy response. -/
def gain (c a t : ℝ) :=
  (modes C).temperature * Real.exp (-2*(a*t)) / ((modes C).κ * c)

/-- A family of candidate stress prescriptions. The parameter q is an
input. Zero keeps the measured form and one half reverses its trace. -/
def stressFromEnergy (c a q : ℝ) (x : Vec 4) :=
  gain C c a (x 0) •
    (form C - (q * minkowskiTrace (form C)) • minkowskiMatrix 4)

/-- The uncorrected tensor describes every probe direction, including
the ones that are invisible to a test restricted to null rays. -/
theorem all_probes (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c)
    (a : ℝ) (x k : Vec 4) :
    Tendsto (arrayFlux (modes C) start C.extra depth (Conformal.probe (linear a) x k))
      (𝓝[≠] 0) (𝓝 (((modes C).κ * c) * (k ⬝ᵥ (stressFromEnergy C c a 0 x *ᵥ k)))) := by
  rw [(settled (modes C) start C.extra (fun _ => 0)
    (design_limit C (fun _ => 0)) depth _).2, direct_energy]
  have e := ContactField.energy_limit (modes C) start deep (Conformal.probe (linear a) x k)
  rw [ArrayData.first_law,Conformal.probe,Matrix.mulVec_smul,dotProduct_smul,
    smul_dotProduct,smul_eq_mul,smul_eq_mul,← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,
    show -(linear a).1 (x 0) + -(linear a).1 (x 0) = -2*(a*x 0) by simp [linear]; ring,
    ← form] at e
  rw [Conformal.probe,stressFromEnergy,zero_mul,zero_smul,sub_zero,
    Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,gain]
  convert e using 2
  have := (modes C).kp
  field_simp

theorem same_flux (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c) (a q : ℝ) :
    ReadsFlux C start depth c a (stressFromEnergy C c a q) := by
  intro x k hk
  have e := all_probes C start deep hc a x k
  simp only [stressFromEnergy,zero_mul,zero_smul,sub_zero,Matrix.smul_mulVec,
    dotProduct_smul,Matrix.sub_mulVec,dotProduct_sub,show k ⬝ᵥ (minkowskiMatrix 4 *ᵥ k) = 0 from hk.1,
    smul_zero] at e ⊢
  exact e

variable {b : ℝ}

theorem offset (h : form C = b • minkowskiMatrix 4 + power C • e00 4)
    (c a q : ℝ) (x : Vec 4) :
    stressFromEnergy C c a q x = source C c a x +
      (gain C c a (x 0) * (b + power C / 2 - q * (4*b - power C))) • minkowskiMatrix 4 := by
  rw [stressFromEnergy,h,minkowskiTrace_comb,source]
  ext i j
  simp [gain,fluid]
  ring

theorem continuity_test (h : form C = b • minkowskiMatrix 4 + power C • e00 4)
    (hc : 0 < c) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    Continuity C c a (stressFromEnergy C c a q) ↔
      b + power C / 2 = q * (4*b - power C) := by
  constructor
  · intro cons
    let r := b + power C / 2 - q * (4*b - power C)
    let v : Vec 4 := fun _ => 1
    have d := (shifted_continuity C c a 0 0 v 0).sub (cons 0 v 0)
    have z : HasDerivAt (fun t => gain C c a t * r) 0 0 := by
      convert d using 1
      · funext t
        simp [offset C h,minkowskiMatrix,v,r]
      · ring
    have e := (((((hasDerivAt_id' (0 : ℝ)).const_mul a).const_mul (-2)).exp.const_mul
      (modes C).temperature).div_const ((modes C).κ * c)).mul_const r
    have eq := z.unique e
    have hp := (modes C).hp
    have kp := (modes C).kp
    have tp : 0 < (modes C).temperature := by unfold ArrayData.temperature; positivity
    apply sub_eq_zero.mp
    change r = 0
    exact (mul_eq_zero.mp eq.symm).resolve_left (by positivity)
  · intro e
    have eq : stressFromEnergy C c a q = fun x => source C c a x + (0 : ℝ) • minkowskiMatrix 4 := by
      funext x
      rw [offset C h,e,sub_self,mul_zero]
    rw [eq]
    exact shifted_continuity C c a 0

theorem raw_fails (bal : Balanced C) (active : 0 < power C) (hc : 0 < c)
    {a : ℝ} (ha : 0 < a) : ¬ Continuity C c a (stressFromEnergy C c a 0) := by
  obtain ⟨b,h⟩ := bal
  have pos : 0 ≤ basisVec 1 ⬝ᵥ (form C *ᵥ basisVec 1) := by
    rw [form,ArrayData.quadratic]
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((modes C).positive_weight i).le (sq_nonneg _)
  rw [h,quad_comb] at pos
  norm_num [minkowskiForm,minkowskiMatrix,Matrix.mulVec_diagonal,basisVec,
    Pi.single_apply,dotProduct,Fin.sum_univ_succ] at pos
  rw [continuity_test C h hc ha]
  linarith

theorem trace_test (bal : Balanced C) (hc : 0 < c) {a : ℝ} (ha : 0 < a) :
    Continuity C c a (stressFromEnergy C c a (1/2)) ↔ form C 0 0 = 0 := by
  obtain ⟨b,h⟩ := bal
  rw [continuity_test C h hc ha,h]
  simp [minkowskiMatrix,e00,ConformalFRW.δ]
  constructor <;> intro e <;> linarith

/-- One spatial probe per coordinate, with the same word length. -/
def triad (r : ℕ) : Design 4 3 where
  ħ := 1
  κ := 1
  hp := one_pos
  kp := one_pos
  extra _ := r
  row i := basisVec i.succ

theorem triad_form (r : ℕ) :
    form (triad r) = power (triad r) • minkowskiMatrix 4 + power (triad r) • e00 4 ∧
    0 < power (triad r) := by
  let w := (modes (triad r)).entropyWeight 0
  have row (i : Fin 3) : (modes (triad r)).row i = basisVec i.succ := rfl
  have wt (i : Fin 3) : (modes (triad r)).entropyWeight i = w := by rfl
  have e : form (triad r) = w • minkowskiMatrix 4 + w • e00 4 := by
    ext i j
    simp only [form,ArrayData.form,wt,row,Fin.sum_univ_succ]
    fin_cases i <;> fin_cases j <;>
      norm_num [minkowskiMatrix,e00,ConformalFRW.δ,basisVec,vecMulVec,Pi.single_apply,Matrix.diagonal_apply]
  have p : power (triad r) = w := by
    rw [power,e,quad_comb,light.1,normalized]
    ring
  rw [p]
  exact ⟨e,(modes (triad r)).positive_weight 0⟩

theorem triad_unique (r : ℕ) (hc : 0 < c) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    Continuity (triad r) c a (stressFromEnergy (triad r) c a q) ↔ q = 1/2 := by
  obtain ⟨h,pos⟩ := triad_form r
  rw [continuity_test _ h hc ha]
  constructor
  · intro e
    apply mul_right_cancel₀ pos.ne'
    linarith
  · intro e
    rw [e]
    ring

theorem four_fails (r : ℕ) (hc : 0 < c) {a : ℝ} (ha : 0 < a) :
    ¬ Continuity (isotropic r) c a (stressFromEnergy (isotropic r) c a (1/2)) := by
  rw [trace_test _ (example_array r).1 hc ha]
  have row (i : Fin 4) : (modes (isotropic r)).row i = basisVec i := rfl
  simp [form,ArrayData.form,row,basisVec,vecMulVec,Pi.single_apply]
  exact ((modes (isotropic r)).positive_weight 0).ne'

/-- The spatial design with trace reversal supplies the density and
satisfies continuity without a separate density datum or continuity input. -/
theorem triad_solution (r : ℕ) (initial : Fin 3 → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c) :
    let D := triad r
    let a := rate D η c
    let S := stressFromEnergy D c a (1/2)
    (Fits D initial depth η c (linear a) ∧ ∃ R, Affine.OnRay (linear a) R ∧ Affine.Endless R) ∧
    ReadsFlux D initial depth c a S ∧ Continuity D c a S ∧
    ∀ x : Vec 4, einsteinL (linear a) 0 x = couplingConstant (modes D).ħ η • S x := by
  intro D a S
  obtain ⟨h,pos⟩ := triad_form r
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos pos (by positivity))
  have init : (linear a).1 0 = 0 := by simp [linear]
  refine ⟨(select D initial deep he hc pos _ init).mpr ⟨⟨_,h⟩,rfl⟩,
    same_flux D initial deep hc a _,(triad_unique r hc ha _).mpr rfl,?_⟩
  intro x
  have eq : S x = source D c a x := by
    unfold S D
    rw [offset _ h]
    rw [show power (triad r) + power (triad r)/2 -
      1/2*(4*power (triad r) - power (triad r)) = 0 by ring,mul_zero,zero_smul,add_zero]
  rw [eq]
  exact field_eq D he hc x

/-! ### Inverse metric variation with the measured response held fixed -/

abbrev FrameTensor := Matrix (Fin 4) (Fin 4) ℝ

/-- Perturb the inverse frame metric in a symmetric rank-one direction. -/
def inversePath (v : Vec 4) (t : ℝ) : FrameTensor :=
  minkowskiMatrix 4 + t • vecMulVec v v

/-- The determinant sign is Lorentzian near zero. Only the derivative
at zero is used. -/
theorem path_det (v : Vec 4) (t : ℝ) :
    -(inversePath v t).det = 1 + t * minkowskiForm v v := by
  have det : (minkowskiMatrix 4).det = -1 := by
    norm_num [minkowskiMatrix,Matrix.det_diagonal,Fin.prod_univ_succ]
  rw [← neg_one_mul,← det,← Matrix.det_mul,inversePath,Matrix.mul_add,
    minkowskiMatrix_mul_self,Matrix.mul_smul,Matrix.mul_vecMulVec,
    ← Matrix.smul_vecMulVec,Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,smul_eq_mul]
  rfl

/-- Local scalar density for the supplied inverse metric. Its volume
factor is the reciprocal square root of the negative determinant.
The measured covariant form A is frozen during variation. -/
def densityAt (A G : FrameTensor) : ℝ :=
  (G * A).trace / Real.sqrt (-G.det)

def reverseTrace (A : FrameTensor) : FrameTensor :=
  A - (minkowskiTrace A / 2) • minkowskiMatrix 4

theorem metric_derivative (A : FrameTensor) (v : Vec 4) :
    HasDerivAt (fun t => densityAt A (inversePath v t))
      (v ⬝ᵥ (reverseTrace A *ᵥ v)) 0 := by
  have path (t : ℝ) : densityAt A (inversePath v t) =
      (minkowskiTrace A + t * (v ⬝ᵥ (A *ᵥ v))) / Real.sqrt (1 + t * minkowskiForm v v) := by
    rw [densityAt,path_det,inversePath,Matrix.add_mul,Matrix.smul_mul,
      Matrix.trace_add,Matrix.trace_smul,Matrix.vecMulVec_mul,Matrix.trace_vecMulVec,
      dotProduct_mulVec,dotProduct_comm v,smul_eq_mul]
    rfl
  simp only [path]
  have u := ((hasDerivAt_id' (0 : ℝ)).mul_const (v ⬝ᵥ (A *ᵥ v))).const_add (minkowskiTrace A)
  have w := (((hasDerivAt_id' (0 : ℝ)).mul_const (minkowskiForm v v)).const_add 1).sqrt
    (by norm_num)
  convert u.div w (by norm_num) using 1
  rw [reverseTrace,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,
    dotProduct_smul,smul_eq_mul,← minkowskiForm]
  norm_num
  ring

/-- All rank-one derivatives, including off the null cone, fix a unique
symmetric tensor. -/
def Variation (A S : FrameTensor) :=
  S.IsSymm ∧ ∀ v : Vec 4, HasDerivAt (fun t => densityAt A (inversePath v t))
    (v ⬝ᵥ (S *ᵥ v)) 0

theorem polarized {A B : FrameTensor} (sa : A.IsSymm) (sb : B.IsSymm)
    (e : ∀ v : Vec 4, v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (B *ᵥ v)) : A = B := by
  ext i j
  have h := e (basisVec i + basisVec j)
  rw [symm_quad_add sa,symm_quad_add sb,e (basisVec i),e (basisVec j),
    basisVec_dotProduct_mulVec A i j,basisVec_dotProduct_mulVec B i j] at h
  linarith

theorem variation_iff {A S : FrameTensor} (sa : A.IsSymm) :
    Variation A S ↔ S = reverseTrace A := by
  have sr : (reverseTrace A).IsSymm := sa.sub ((minkowskiMatrix_isSymm 4).smul _)
  constructor
  · rintro ⟨ss,h⟩
    exact polarized ss sr fun v => (h v).unique (metric_derivative A v)
  · rintro rfl
    exact ⟨sr,metric_derivative A⟩

theorem measured_variation (c a : ℝ) (x : Vec 4) (S : FrameTensor) :
    Variation (stressFromEnergy C c a 0 x) S ↔ S = stressFromEnergy C c a (1/2) x := by
  have sym : (stressFromEnergy C c a 0 x).IsSymm := by
    rw [stressFromEnergy,zero_mul,zero_smul,sub_zero]
    exact ((modes C).symmetric _).smul _
  rw [variation_iff sym]
  simp only [reverseTrace,stressFromEnergy,zero_mul,zero_smul,sub_zero,minkowskiTrace,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,smul_sub,smul_smul]
  ring_nf

/-- The measured tensor is determined by the settled directional readings.
No balance or field equation enters the metric variation. -/
def Observed (depth : ℝ → ℕ) (c a : ℝ) (x : Vec 4) (A : FrameTensor) :=
  A.IsSymm ∧ ∀ k : Vec 4,
    Tendsto (arrayFlux (modes C) start C.extra depth (Conformal.probe (linear a) x k))
      (𝓝[≠] 0) (𝓝 (((modes C).κ * c) * (k ⬝ᵥ (A *ᵥ k))))

theorem observed_iff (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c)
    (a : ℝ) (x : Vec 4) (A : FrameTensor) :
    Observed C start depth c a x A ↔ A = stressFromEnergy C c a 0 x := by
  have sym : (stressFromEnergy C c a 0 x).IsSymm := by
    rw [stressFromEnergy,zero_mul,zero_smul,sub_zero]
    exact ((modes C).symmetric _).smul _
  constructor
  · rintro ⟨sa,h⟩
    exact polarized sa sym fun v => mul_left_cancel₀ (mul_pos (modes C).kp hc).ne'
      (tendsto_nhds_unique (h v) (all_probes C start deep hc a x v))
  · rintro rfl
    exact ⟨sym,all_probes C start deep hc a x⟩

def FromVariation (depth : ℝ → ℕ) (c a : ℝ) (S : Vec 4 → FrameTensor) :=
  ∀ x, ∃ A, Observed C start depth c a x A ∧ Variation A (S x)

theorem from_variation_iff (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c)
    (a : ℝ) (S : Vec 4 → FrameTensor) :
    FromVariation C start depth c a S ↔ S = stressFromEnergy C c a (1/2) := by
  constructor
  · intro test
    funext x
    obtain ⟨A,h,v⟩ := test x
    rw [(observed_iff C start deep hc a x A).mp h] at v
    exact (measured_variation C c a x _).mp v
  · rintro rfl x
    exact ⟨_,(observed_iff C start deep hc a x _).mpr rfl,
      (measured_variation C c a x _).mpr rfl⟩

theorem spatial_rows : form C 0 0 = 0 ↔ ∀ i, C.row i 0 = 0 := by
  rw [← basisVec_dotProduct_mulVec (form C) 0 0,form,ArrayData.quadratic]
  have entry (i : Fin n) : (modes C).row i ⬝ᵥ basisVec 0 = C.row i 0 := by
    change C.row i ⬝ᵥ basisVec 0 = _
    simp [basisVec,Pi.single_apply,dotProduct]
  simp only [entry]
  constructor
  · intro h i
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg ((modes C).positive_weight j).le (sq_nonneg (C.row j 0)))).mp h i
      (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left ((modes C).positive_weight i).ne')
  · intro h
    simp [h]

theorem variation_continuity (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c)
    {a : ℝ} (ha : 0 < a) (bal : Balanced C) {S : Vec 4 → FrameTensor}
    (obs : FromVariation C start depth c a S) :
    Continuity C c a S ↔ ∀ i, C.row i 0 = 0 := by
  rw [(from_variation_iff C start deep hc a S).mp obs,trace_test C bal hc ha,spatial_rows]

/-- For balanced arrays passing the variation and continuity tests,
the metric shift vanishes throughout the chart. -/
theorem variation_field (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (active : 0 < power C) (bal : Balanced C) {S : Vec 4 → FrameTensor}
    (obs : FromVariation C start depth c (rate C η c) S)
    (cons : Continuity C c (rate C η c) S) :
    Fits C start depth η c (linear (rate C η c)) ∧ ReadsFlux C start depth c (rate C η c) S ∧
      ∀ x : Vec 4, einsteinL (linear (rate C η c)) 0 x =
        couplingConstant (modes C).ħ η • S x := by
  have ha : 0 < rate C η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  rw [(from_variation_iff C start deep hc _ S).mp obs] at cons ⊢
  have h0 := (trace_test C bal hc ha).mp cons
  refine ⟨(realization C start deep bal he hc).1,same_flux C start deep hc _ _,?_⟩
  obtain ⟨b,h⟩ := bal
  rw [h] at h0
  simp [minkowskiMatrix,e00,ConformalFRW.δ] at h0
  have e : b + power C/2 - 1/2*(4*b - power C) = 0 := by linarith
  intro x
  rw [offset C h,e,mul_zero,zero_smul,add_zero]
  exact field_eq C he hc x

/-- Existence and uniqueness from the measured response, including the
spatial criterion and both chart tests. -/
theorem spatial_iff_solution (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) (active : 0 < power C) (bal : Balanced C) :
    let a := rate C η c
    (∀ i, C.row i 0 = 0) ↔
      ∃! S : Vec 4 → FrameTensor, FromVariation C start depth c a S ∧
        Continuity C c a S ∧ Fits C start depth η c (linear a) ∧
        ReadsFlux C start depth c a S ∧
        ∀ x : Vec 4, einsteinL (linear a) 0 x = couplingConstant (modes C).ħ η • S x := by
  intro a
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos active (by positivity))
  constructor
  · intro rows
    have obs := (from_variation_iff C start deep hc a _).mpr rfl
    have cons := (variation_continuity C start deep hc ha bal obs).mpr rows
    exact ⟨_,⟨obs,cons,variation_field C start deep he hc active bal obs cons⟩,
      fun S h => (from_variation_iff C start deep hc a S).mp h.1⟩
  · rintro ⟨S,⟨obs,cons,_⟩,_⟩
    exact (variation_continuity C start deep hc ha bal obs).mp cons

theorem triad_variation (r : ℕ) (initial : Fin 3 → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c) :
    let D := triad r
    let a := rate D η c
    ∃! S : Vec 4 → FrameTensor, FromVariation D initial depth c a S ∧
      Continuity D c a S ∧ Fits D initial depth η c (linear a) ∧
      ReadsFlux D initial depth c a S ∧
      ∀ x : Vec 4, einsteinL (linear a) 0 x = couplingConstant (modes D).ħ η • S x := by
  obtain ⟨h,pos⟩ := triad_form r
  apply (spatial_iff_solution _ initial deep he hc pos ⟨_,h⟩).mp
  intro i
  simp [triad,basisVec]

/-! ### Local densities from a flat calibration and change of frame -/

def frameMetric (P : FrameTensor) := P * minkowskiMatrix 4 * Pᵀ

/-- At the reference frame the scalar is a symmetric linear contraction.
One spatial unit fixes the normalization.
The change of frame transports a density of weight one. -/
structure FrameLaw (D : FrameTensor → FrameTensor → ℝ) : Prop where
  flat : ∃ W : FrameTensor, W.IsSymm ∧ W 1 1 = 1 ∧
    ∀ A, D A (minkowskiMatrix 4) = (W * A).trace
  change : ∀ A P : FrameTensor, P.det ≠ 0 →
    D A (frameMetric P) * |P.det| = D (Pᵀ * A * P) (minkowskiMatrix 4)

theorem frame_det (P : FrameTensor) : -(frameMetric P).det = P.det ^ 2 := by
  have det : (minkowskiMatrix 4).det = -1 := by
    norm_num [minkowskiMatrix,Matrix.det_diagonal,Fin.prod_univ_succ]
  rw [frameMetric,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,det]
  ring

theorem frame_trace (P A : FrameTensor) :
    (frameMetric P * A).trace = minkowskiTrace (Pᵀ * A * P) := by
  rw [frameMetric,minkowskiTrace,Matrix.mul_assoc P,Matrix.mul_assoc P,
    Matrix.trace_mul_comm P]
  simp only [Matrix.mul_assoc]

/-- A rank-one frame update covers null directions as well. -/
def updateFrame (v : Vec 4) (s : ℝ) : FrameTensor :=
  1 + s • (vecMulVec v v * minkowskiMatrix 4)

theorem frame_update (v : Vec 4) (s : ℝ) :
    frameMetric (updateFrame v s) = inversePath v (2*s + s^2*minkowskiForm v v) := by
  have eta : (minkowskiMatrix 4)ᵀ = minkowskiMatrix 4 := minkowskiMatrix_isSymm 4
  have triple : vecMulVec v v * minkowskiMatrix 4 * vecMulVec v v =
      minkowskiForm v v • vecMulVec v v := by
    rw [Matrix.vecMulVec_mul,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul,
      ← dotProduct_mulVec]
    rfl
  rw [frameMetric,updateFrame,Matrix.transpose_add,Matrix.transpose_one,
    Matrix.transpose_smul,Matrix.transpose_mul,eta,Matrix.transpose_vecMulVec,
    Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,
    minkowskiMatrix_mul_self,Matrix.mul_one,Matrix.mul_add,Matrix.mul_one,
    Matrix.mul_smul,Matrix.add_mul,← Matrix.mul_assoc,minkowskiMatrix_mul_self,
    Matrix.one_mul,Matrix.smul_mul,← Matrix.mul_assoc,triple,inversePath]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem path_frame (v : Vec 4) (t : ℝ) (pos : 0 < 1 + t*minkowskiForm v v) :
    ∃ P : FrameTensor, P.det ≠ 0 ∧ frameMetric P = inversePath v t := by
  let u := Real.sqrt (1 + t*minkowskiForm v v)
  have hu : u^2 = 1 + t*minkowskiForm v v := Real.sq_sqrt pos.le
  have hn : 0 < 1 + u := by unfold u; positivity
  let s := t / (1 + u)
  have step : 2*s + s^2*minkowskiForm v v = t := by
    unfold s
    field_simp
    linear_combination -t * hu
  have e := frame_update v s
  rw [step] at e
  refine ⟨_,?_,e⟩
  have det := frame_det (updateFrame v s)
  rw [e,path_det] at det
  intro h
  rw [h] at det
  linarith

theorem reflection (v w : Vec 4) (hv : minkowskiForm v v = 0)
    (hw : minkowskiForm w w = 0) (cross : minkowskiForm v w ≠ 0) :
    ∃ P : FrameTensor, frameMetric P = minkowskiMatrix 4 ∧ Pᵀ *ᵥ v = w := by
  let g := minkowskiMatrix 4
  let u := g *ᵥ (v - w)
  have gu : g *ᵥ u = v - w := by
    unfold u g
    rw [mulVec_mulVec,minkowskiMatrix_mul_self,one_mulVec]
  have uv : u ⬝ᵥ v = -minkowskiForm v w := by
    rw [dotProduct_comm]
    unfold u g
    rw [mulVec_sub,dotProduct_sub,← minkowskiForm,hv,zero_sub]
    rfl
  have uw : u ⬝ᵥ w = minkowskiForm v w := by
    unfold u g
    rw [mulVec_sub,sub_dotProduct,dotProduct_comm _ w,
      symm_dotProduct_mulVec_comm (minkowskiMatrix_isSymm 4) v w,
      dotProduct_comm _ w,show w ⬝ᵥ (minkowskiMatrix 4 *ᵥ w) = 0 from hw,sub_zero]
    rfl
  have q : minkowskiForm u u = -2*minkowskiForm v w := by
    change u ⬝ᵥ (g *ᵥ u) = _
    rw [gu,dotProduct_sub,uv,uw]
    ring
  let s := (minkowskiForm v w)⁻¹
  refine ⟨updateFrame u s,?_,?_⟩
  · rw [frame_update,q,show 2*s + s^2*(-2*minkowskiForm v w) = 0 by
          unfold s
          field_simp
          ring]
    simp [inversePath]
  · have outer : vecMulVec u u *ᵥ v = (u ⬝ᵥ v) • u := by
      rw [vecMulVec_mulVec]
      ext i
      exact mul_comm _ _
    have eta : gᵀ = g := minkowskiMatrix_isSymm 4
    change (1 + s • (vecMulVec u u * g))ᵀ *ᵥ v = w
    rw [transpose_add,transpose_one,transpose_smul,transpose_mul,eta,transpose_vecMulVec,
      add_mulVec,one_mulVec,smul_mulVec,← mulVec_mulVec,outer,mulVec_smul,gu,uv,smul_smul,
      show s * -minkowskiForm v w = -1 by unfold s; field_simp]
    simp

theorem transport_null (D : FrameTensor → FrameTensor → ℝ)
    (change : ∀ A P : FrameTensor, P.det ≠ 0 →
      D A (frameMetric P) * |P.det| = D (Pᵀ * A * P) (minkowskiMatrix 4))
    (v w : Vec 4) (hv : minkowskiForm v v = 0)
    (hw : minkowskiForm w w = 0) (cross : minkowskiForm v w ≠ 0) :
    D (vecMulVec v v) (minkowskiMatrix 4) = D (vecMulVec w w) (minkowskiMatrix 4) := by
  obtain ⟨P,iso,map⟩ := reflection v w hv hw cross
  have det := frame_det P
  rw [iso] at det
  norm_num [minkowskiMatrix,Matrix.det_diagonal,Fin.prod_univ_succ] at det
  have abs : |P.det| = 1 := by rw [← Real.sqrt_sq_eq_abs,← det,Real.sqrt_one]
  have hp : P.det ≠ 0 := by intro h; simp [h] at abs
  have e := change (vecMulVec v v) P hp
  have row : v ᵥ* P = w := by simpa using (vecMul_transpose Pᵀ v).trans map
  rw [iso,abs,mul_one,mul_vecMulVec,map,vecMulVec_mul,row] at e
  exact e

/-- Two frame reflections compare a null vector with twice itself.
The quadratic scaling then forces the flat contraction to vanish. -/
theorem flat_null {D : FrameTensor → FrameTensor → ℝ} (law : FrameLaw D)
    (v : Vec 4) (hv : IsNull v) : D (vecMulVec v v) (minkowskiMatrix 4) = 0 := by
  let w := minkowskiMatrix 4 *ᵥ v
  have gw : minkowskiMatrix 4 *ᵥ w = v := by
    unfold w
    rw [mulVec_mulVec,minkowskiMatrix_mul_self,one_mulVec]
  have hw : minkowskiForm w w = 0 := by
    rw [minkowskiForm,gw,dotProduct_comm]
    exact hv.1
  have cross : minkowskiForm v w ≠ 0 := by
    rw [minkowskiForm,gw]
    exact fun e => hv.2 (dotProduct_self_eq_zero.mp e)
  have h2 : minkowskiForm ((2 : ℝ) • v) ((2 : ℝ) • v) = 0 := by
    rw [minkowskiForm,mulVec_smul,dotProduct_smul,smul_dotProduct,← minkowskiForm,hv.1]
    simp
  have c2 : minkowskiForm ((2 : ℝ) • v) w ≠ 0 := by
    rw [minkowskiForm,smul_dotProduct,smul_eq_mul,← minkowskiForm]
    exact mul_ne_zero (by norm_num) cross
  have e := (transport_null D law.change v w hv.1 hw cross).trans
    (transport_null D law.change _ w h2 hw c2).symm
  obtain ⟨W,_,_,flat⟩ := law.flat
  rw [flat,flat,smul_vecMulVec,vecMulVec_smul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul] at e
  rw [flat]
  linarith

theorem flat_trace {D : FrameTensor → FrameTensor → ℝ} (law : FrameLaw D)
    (A : FrameTensor) : D A (minkowskiMatrix 4) = minkowskiTrace A := by
  obtain ⟨W,s,norm,flat⟩ := law.flat
  have vanish (v : Vec 4) (hv : IsNull v) : v ⬝ᵥ (W *ᵥ v) = 0 := by
    have e := flat_null law v hv
    rw [flat,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm] at e
    exact e
  obtain ⟨b,e,_⟩ := symm_eq_smul_minkowski_of_null_vanish (by decide : 3 ≤ 4) W s vanish
  rw [e] at norm
  norm_num [minkowskiMatrix] at norm
  rw [flat,e,norm,one_smul]
  rfl

theorem density_law : FrameLaw densityAt := by
  have det : (minkowskiMatrix 4).det = -1 := by
    norm_num [minkowskiMatrix,Matrix.det_diagonal,Fin.prod_univ_succ]
  have flat (A : FrameTensor) : densityAt A (minkowskiMatrix 4) =
      (minkowskiMatrix 4 * A).trace := by simp [densityAt,det]
  constructor
  · exact ⟨_,minkowskiMatrix_isSymm 4,by norm_num [minkowskiMatrix],flat⟩
  · intro A P hp
    rw [flat,densityAt,frame_det,Real.sqrt_sq_eq_abs,frame_trace,
      div_mul_cancel₀ _ (abs_ne_zero.mpr hp)]
    rfl

theorem frame_unique {D : FrameTensor → FrameTensor → ℝ} (law : FrameLaw D)
    (A P : FrameTensor) (hp : P.det ≠ 0) :
    D A (frameMetric P) = densityAt A (frameMetric P) := by
  apply mul_right_cancel₀ (abs_ne_zero.mpr hp)
  rw [law.change A P hp,density_law.change A P hp,flat_trace law,flat_trace density_law]

theorem path_unique {D : FrameTensor → FrameTensor → ℝ} (law : FrameLaw D)
    (A : FrameTensor) (v : Vec 4) :
    (fun t => D A (inversePath v t)) =ᶠ[𝓝 0] fun t => densityAt A (inversePath v t) := by
  have f : Continuous (fun t : ℝ => 1 + t*minkowskiForm v v) := by fun_prop
  filter_upwards [f.continuousAt.eventually (Ioi_mem_nhds (show (0 : ℝ) <
    1 + 0*minkowskiForm v v by simp))] with t ht
  obtain ⟨P,hp,e⟩ := path_frame v t ht
  rw [← e]
  exact frame_unique law A P hp

def FrameResponse (D : FrameTensor → FrameTensor → ℝ) (A S : FrameTensor) :=
  S.IsSymm ∧ ∀ v : Vec 4, HasDerivAt (fun t => D A (inversePath v t))
    (v ⬝ᵥ (S *ᵥ v)) 0

theorem response_iff {D : FrameTensor → FrameTensor → ℝ} (law : FrameLaw D)
    (A S : FrameTensor) : FrameResponse D A S ↔ Variation A S := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s,fun v => (h v).congr_of_eventuallyEq (path_unique law A v).symm⟩
  · rintro ⟨s,h⟩
    exact ⟨s,fun v => (h v).congr_of_eventuallyEq (path_unique law A v)⟩

/-- The measured source is the same for every law satisfying calibration
and transport. The density away from the Lorentzian orbit is irrelevant. -/
theorem frame_solution {D : FrameTensor → FrameTensor → ℝ} (law : FrameLaw D)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (active : 0 < power C) (bal : Balanced C) :
    let a := rate C η c
    (∀ i, C.row i 0 = 0) ↔
      ∃! S : Vec 4 → FrameTensor,
        (∀ x, ∃ A, Observed C start depth c a x A ∧ FrameResponse D A (S x)) ∧
        Continuity C c a S ∧ Fits C start depth η c (linear a) ∧
        ReadsFlux C start depth c a S ∧
        ∀ x : Vec 4, einsteinL (linear a) 0 x = couplingConstant (modes C).ħ η • S x := by
  simp only [response_iff law]
  exact spatial_iff_solution C start deep he hc active bal


/-! ### Selecting the Jacobian weight by continuity -/

/-- Allow an unknown multiplicative weight of the absolute Jacobian.
Only its derivative at the identity is assumed to exist. -/
structure WeightLaw (D : FrameTensor → FrameTensor → ℝ) (J : ℝ → ℝ) (β : ℝ) : Prop where
  unit : J 1 = 1
  product : ∀ x y : ℝ, 0 < x → 0 < y → J (x*y) = J x * J y
  slope : HasDerivAt J β 1
  flat : ∃ W : FrameTensor, W.IsSymm ∧ W 1 1 = 1 ∧
    ∀ A, D A (minkowskiMatrix 4) = (W * A).trace
  change : ∀ A P : FrameTensor, P.det ≠ 0 →
    D A (frameMetric P) * J |P.det| = D (Pᵀ * A * P) (minkowskiMatrix 4)

variable {D : FrameTensor → FrameTensor → ℝ} {J : ℝ → ℝ} {β : ℝ}

theorem weight_example : WeightLaw densityAt id 1 :=
  ⟨rfl,fun _ _ _ _ => rfl,hasDerivAt_id 1,density_law.flat,density_law.change⟩

/-- An auxiliary density lets the reflection argument apply without
assuming the unknown weight is itself the ordinary Jacobian. -/
def adjusted (D : FrameTensor → FrameTensor → ℝ) (J : ℝ → ℝ) (A G : FrameTensor) :=
  D A G * J (Real.sqrt (-G.det)) / Real.sqrt (-G.det)

theorem adjusted_law (law : WeightLaw D J β) : FrameLaw (adjusted D J) := by
  have flat (A : FrameTensor) : adjusted D J A (minkowskiMatrix 4) = D A (minkowskiMatrix 4) := by
    have det : (minkowskiMatrix 4).det = -1 := by
      norm_num [minkowskiMatrix,Matrix.det_diagonal,Fin.prod_univ_succ]
    simp [adjusted,det,law.unit]
  constructor
  · obtain ⟨W,s,h,e⟩ := law.flat
    exact ⟨W,s,h,fun A => (flat A).trans (e A)⟩
  · intro A P hp
    rw [flat,adjusted,frame_det,Real.sqrt_sq_eq_abs,div_mul_cancel₀ _ (abs_ne_zero.mpr hp),
      law.change A P hp]

theorem weighted_path (law : WeightLaw D J β) (A : FrameTensor) (v : Vec 4) :
    (fun t => D A (inversePath v t) * J (Real.sqrt (1 + t*minkowskiForm v v))) =ᶠ[𝓝 0]
      fun t => minkowskiTrace A + t * (v ⬝ᵥ (A *ᵥ v)) := by
  have f : Continuous (fun t : ℝ => 1 + t*minkowskiForm v v) := by fun_prop
  filter_upwards [path_unique (adjusted_law law) A v,
    f.continuousAt.eventually (Ioi_mem_nhds (show (0 : ℝ) <
      1 + 0*minkowskiForm v v by simp))] with t eq ht
  change 0 < 1 + t*minkowskiForm v v at ht
  change adjusted D J A (inversePath v t) = densityAt A (inversePath v t) at eq
  rw [adjusted,densityAt,path_det] at eq
  have e := (div_left_inj₀ (Real.sqrt_pos.mpr ht).ne').mp eq
  rw [e,inversePath,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,
    Matrix.vecMulVec_mul,Matrix.trace_vecMulVec,dotProduct_mulVec,dotProduct_comm v,smul_eq_mul]
  rfl

theorem weighted_derivative (law : WeightLaw D J β) {A S : FrameTensor}
    (resp : FrameResponse D A S) (v : Vec 4) :
    v ⬝ᵥ (S *ᵥ v) + minkowskiTrace A * (β * (minkowskiForm v v / 2)) =
      v ⬝ᵥ (A *ᵥ v) := by
  have h := weighted_path law A v
  have base := h.eq_of_nhds
  simp only [zero_mul,add_zero,Real.sqrt_one,law.unit,mul_one] at base
  have w := (((hasDerivAt_id' (0 : ℝ)).mul_const (minkowskiForm v v)).const_add 1).sqrt
    (by norm_num)
  have j := law.slope
  have dj := (show HasDerivAt J β (Real.sqrt (1 + 0*minkowskiForm v v)) by simpa using j).comp
    (0 : ℝ) w
  have d := (resp.2 v).mul dj
  have u := ((hasDerivAt_id' (0 : ℝ)).mul_const (v ⬝ᵥ (A *ᵥ v))).const_add (minkowskiTrace A)
  have e := d.unique (u.congr_of_eventuallyEq h)
  simpa [Function.comp_def,law.unit,base] using e

theorem weighted_response (law : WeightLaw D J β) (c a : ℝ) (x : Vec 4)
    {S : FrameTensor} (resp : FrameResponse D (stressFromEnergy C c a 0 x) S) :
    S = stressFromEnergy C c a (β/2) x := by
  have sym : (stressFromEnergy C c a (β/2) x).IsSymm :=
    (((modes C).symmetric _).sub ((minkowskiMatrix_isSymm 4).smul _)).smul _
  apply polarized resp.1 sym
  intro v
  have e := weighted_derivative law resp v
  simp only [stressFromEnergy,zero_mul,zero_smul,sub_zero,minkowskiTrace,
    Matrix.mul_smul,Matrix.trace_smul,Matrix.smul_mulVec,Matrix.sub_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,minkowskiForm] at e ⊢
  linear_combination e

/-- Multiplicativity transports the derivative at one to every
positive scale. With unit slope the ratio to the Jacobian is constant. -/
theorem weight_global (law : WeightLaw D J β) (one : β = 1) :
    ∀ x : ℝ, 0 < x → J x = x := by
  subst β
  let g (t : ℝ) := J (Real.exp t) / Real.exp t
  have d (t : ℝ) : HasDerivAt g 0 t := by
    have j : HasDerivAt J 1 (Real.exp (t - t)) := by simpa using law.slope
    have step := (j.comp t (((hasDerivAt_id' t).sub_const t).exp)).const_mul (J (Real.exp t))
    have dj : HasDerivAt (fun u => J (Real.exp u)) (J (Real.exp t)) t := by
      have shift : (fun u => J (Real.exp u)) =
          fun u => J (Real.exp t) * J (Real.exp (u - t)) := by
        funext u
        rw [← law.product _ _ (Real.exp_pos _) (Real.exp_pos _),← Real.exp_add,show t + (u - t) = u by ring]
      rw [shift]
      simpa [Function.comp_def] using step
    convert dj.div (Real.hasDerivAt_exp t) (Real.exp_pos t).ne' using 1
    ring
  intro x hx
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) (Real.log x) 0
  simpa [g,Real.exp_log hx,law.unit,div_eq_iff hx.ne'] using e

def WeightedReadout (D : FrameTensor → FrameTensor → ℝ) (depth : ℝ → ℕ)
    (c a : ℝ) (S : Vec 4 → FrameTensor) :=
  ∀ x, ∃ A, Observed C start depth c a x A ∧ FrameResponse D A (S x)

theorem weight_selected (law : WeightLaw D J β) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (hc : 0 < c) {a : ℝ} (ha : 0 < a) (active : 0 < power C) (bal : Balanced C)
    (rows : ∀ i, C.row i 0 = 0) {S : Vec 4 → FrameTensor}
    (readout : WeightedReadout C start D depth c a S) (cons : Continuity C c a S) :
    β = 1 ∧ (∀ x : ℝ, 0 < x → J x = x) ∧ FrameLaw D := by
  have eq : S = stressFromEnergy C c a (β/2) := by
    funext x
    obtain ⟨A,h,r⟩ := readout x
    rw [(observed_iff C start deep hc a x A).mp h] at r
    exact weighted_response C law c a x r
  rw [eq] at cons
  obtain ⟨b,h⟩ := bal
  have z := (spatial_rows C).mpr rows
  rw [h] at z
  simp [minkowskiMatrix,e00,ConformalFRW.δ] at z
  have p : b = power C := by linarith
  have test := (continuity_test C h hc ha _).mp cons
  rw [p] at test
  have one : β = 1 := by
    apply mul_right_cancel₀ active.ne'
    linarith
  have scale := weight_global law one
  refine ⟨one,scale,law.flat,?_⟩
  intro A P hp
  simpa only [scale _ (abs_pos.mpr hp)] using law.change A P hp

theorem weight_field (law : WeightLaw D J β) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) (active : 0 < power C) (bal : Balanced C)
    (rows : ∀ i, C.row i 0 = 0) :
    let a := rate C η c
    (∃ S, WeightedReadout C start D depth c a S ∧ Continuity C c a S) ↔
      (∀ x : ℝ, 0 < x → J x = x) ∧
      ∃! S, WeightedReadout C start D depth c a S ∧ Continuity C c a S ∧
        Fits C start depth η c (linear a) ∧ ReadsFlux C start depth c a S ∧
        ∀ x : Vec 4, einsteinL (linear a) 0 x = couplingConstant (modes C).ħ η • S x := by
  intro a
  constructor
  · rintro ⟨S,h,cons⟩
    have ha : 0 < a := Real.sqrt_pos.mpr (div_pos active (by positivity))
    obtain ⟨_,j,f⟩ := weight_selected C start law deep hc ha active bal rows h cons
    exact ⟨j,(frame_solution C start f deep he hc active bal).mp rows⟩
  · rintro ⟨_,S,⟨h,cons,_⟩,_⟩
    exact ⟨S,h,cons⟩

/-- For spatial arrays, ordinary Jacobian transport is both necessary
and sufficient for a conserved readout in the expanding chart. -/
theorem weight_iff (law : WeightLaw D J β) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) (active : 0 < power C) (bal : Balanced C)
    (rows : ∀ i, C.row i 0 = 0) :
    let a := rate C η c
    (∃ S, WeightedReadout C start D depth c a S ∧ Continuity C c a S) ↔
      ∀ x : ℝ, 0 < x → J x = x := by
  intro a
  have e := weight_field C start law deep he hc active bal rows
  dsimp only at e
  unfold a
  rw [e]
  refine ⟨And.left,fun j => ⟨j,?_⟩⟩
  have f : FrameLaw D := by
    refine ⟨law.flat,?_⟩
    intro A P hp
    simpa only [j _ (abs_pos.mpr hp)] using law.change A P hp
  exact (frame_solution C start f deep he hc active bal).mp rows

/-- A second transport rule provides a control when time coupling is allowed. -/
def doubleDensity (A G : FrameTensor) := densityAt A G / Real.sqrt (-G.det)

theorem double_law : WeightLaw doubleDensity (fun x => x*x) 2 := by
  have flat (A : FrameTensor) : doubleDensity A (minkowskiMatrix 4) =
      densityAt A (minkowskiMatrix 4) := by
    have det : (minkowskiMatrix 4).det = -1 := by
      norm_num [minkowskiMatrix,Matrix.det_diagonal,Fin.prod_univ_succ]
    simp [doubleDensity,det]
  refine ⟨by norm_num,fun _ _ _ _ => by ring,?_,?_,?_⟩
  · convert (hasDerivAt_id' (1 : ℝ)).mul (hasDerivAt_id' (1 : ℝ)) using 1
    norm_num
  · obtain ⟨W,s,h,e⟩ := density_law.flat
    exact ⟨W,s,h,fun A => (flat A).trans (e A)⟩
  · intro A P hp
    rw [flat,doubleDensity,frame_det,Real.sqrt_sq_eq_abs,← mul_assoc,
      div_mul_cancel₀ _ (abs_ne_zero.mpr hp),density_law.change A P hp]

theorem double_response (c a : ℝ) (x : Vec 4) :
    FrameResponse doubleDensity (stressFromEnergy C c a 0 x) (stressFromEnergy C c a 1 x) := by
  refine ⟨(((modes C).symmetric _).sub ((minkowskiMatrix_isSymm 4).smul _)).smul _,?_⟩
  intro v
  let A := stressFromEnergy C c a 0 x
  have w := (((hasDerivAt_id' (0 : ℝ)).mul_const (minkowskiForm v v)).const_add 1).sqrt
    (by norm_num)
  simp only [doubleDensity,path_det]
  have e := (metric_derivative A v).div w (by norm_num)
  convert e using 1
  have base : densityAt A (inversePath v 0) = minkowskiTrace A := by
    rw [densityAt,path_det]
    simp [inversePath,minkowskiTrace]
  rw [base]
  simp only [A,reverseTrace,stressFromEnergy,zero_mul,zero_smul,sub_zero,minkowskiTrace,
    Matrix.mul_smul,Matrix.trace_smul,Matrix.smul_mulVec,Matrix.sub_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,minkowskiForm,add_zero,Real.sqrt_one]
  ring

theorem four_double (r : ℕ) (initial : Fin 4 → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c) {a : ℝ} (ha : 0 < a) :
    ∃ S, WeightedReadout (isotropic r) initial doubleDensity depth c a S ∧
      Continuity (isotropic r) c a S := by
  let D := isotropic r
  refine ⟨stressFromEnergy D c a 1,fun x =>
    ⟨_,(observed_iff D initial deep hc a x _).mpr rfl,double_response D c a x⟩,?_⟩
  obtain ⟨b,h⟩ := (example_array r).1
  have diag : form D 0 0 = form D 1 1 := by
    have row (i : Fin 4) : (modes D).row i = basisVec i := rfl
    have wt (i : Fin 4) : (modes D).entropyWeight i = (modes D).entropyWeight 0 := by rfl
    simp [form,ArrayData.form,row,basisVec,vecMulVec,Pi.single_apply,wt]
  unfold D at diag
  rw [h] at diag
  norm_num [minkowskiMatrix,e00,ConformalFRW.δ] at diag
  rw [continuity_test _ h hc ha]
  linarith

/-! ### Rank and minimum number of coupling rows -/

/-- The entropy weights are positive. Incorporate them into the rows
so their Gram matrix is exactly the measured form before normalization. -/
def weightedRows : Matrix (Fin n) (Fin 4) ℝ :=
  Matrix.of fun i j => Real.sqrt ((modes C).entropyWeight i) * C.row i j

theorem gram : (weightedRows C)ᵀ * weightedRows C = form C := by
  ext i j
  rw [Matrix.mul_apply,form,ArrayData.form,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [weightedRows,Matrix.transpose_apply,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul,vecMulVec_apply]
  change _ = (modes C).entropyWeight k * (C.row k i * C.row k j)
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt ((modes C).positive_weight k).le]

theorem rank_budget : (form C).rank ≤ n := by
  rw [← gram]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem diagonal_form (h : form C = b • minkowskiMatrix 4 + power C • e00 4) :
    form C = Matrix.diagonal (fun i : Fin 4 => if i = 0 then power C - b else b) := by
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [minkowskiMatrix,Matrix.diagonal_apply,e00,ConformalFRW.δ]
  ring

theorem balanced_rank (h : form C = b • minkowskiMatrix 4 + power C • e00 4) :
    (form C).rank = (if b = power C then 0 else 1) + (if b = 0 then 0 else 3) := by
  classical
  rw [diagonal_form C h,Matrix.rank_diagonal,Fintype.card_subtype,
    show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  by_cases e : b = power C <;> by_cases z : b = 0 <;>
    simp [Finset.filter_insert,Finset.filter_singleton,sub_eq_zero,e,z] <;> grind

theorem diagonal_nonneg (i : Fin 4) : 0 ≤ form C i i := by
  rw [← basisVec_dotProduct_mulVec (form C) i i,form,ArrayData.quadratic]
  exact Finset.sum_nonneg fun j _ => mul_nonneg ((modes C).positive_weight j).le (sq_nonneg _)

/-- Continuity quantifies the trade between spatial response and
Jacobian slope, independently of any bound on the number of rows. -/
theorem slope_relation (law : WeightLaw D J β) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (hc : 0 < c) {a : ℝ} (ha : 0 < a)
    (h : form C = b • minkowskiMatrix 4 + power C • e00 4) {S : Vec 4 → FrameTensor}
    (readout : WeightedReadout C start D depth c a S) (cons : Continuity C c a S) :
    2*b + power C = β * (4*b - power C) := by
  have eq : S = stressFromEnergy C c a (β/2) := by
    funext x
    obtain ⟨A,m,r⟩ := readout x
    rw [(observed_iff C start deep hc a x A).mp m] at r
    exact weighted_response C law c a x r
  rw [eq] at cons
  linear_combination 2 * (continuity_test C h hc ha _).mp cons

/-- At nonnegative slope, a conserved active balanced response has
rank three or four. Pure time coupling would require slope minus one. -/
theorem rank_cases (law : WeightLaw D J β) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (hc : 0 < c) {a : ℝ} (ha : 0 < a) (active : 0 < power C) (bal : Balanced C)
    (sign : 0 ≤ β) {S : Vec 4 → FrameTensor}
    (readout : WeightedReadout C start D depth c a S) (cons : Continuity C c a S) :
    ((form C).rank = 3 ∧ β = 1 ∧ ∀ i, C.row i 0 = 0) ∨
    ((form C).rank = 4 ∧ 1 < β ∧ ∃ i, C.row i 0 ≠ 0) := by
  obtain ⟨b,h⟩ := bal
  have e := slope_relation C start law deep hc ha h readout cons
  have hb := diagonal_nonneg C 1
  have hi := diagonal_nonneg C 0
  rw [diagonal_form C h] at hb hi
  norm_num at hb hi
  have pos : 0 < 4*b - power C := by
    by_contra! contra
    linarith [mul_nonpos_of_nonneg_of_nonpos sign contra]
  have nz : b ≠ 0 := by linarith
  rw [balanced_rank C h,ite_eq_right nz]
  by_cases eq : b = power C
  · left
    refine ⟨by simp [eq],?_,?_⟩
    · apply mul_right_cancel₀ pos.ne'
      linarith
    · rw [← spatial_rows,diagonal_form C h]
      simp [eq]
  · right
    refine ⟨by simp [eq],?_,?_⟩
    · apply (mul_lt_mul_iff_left₀ pos).mp
      have := lt_of_le_of_ne hi eq
      linarith
    · by_contra! all
      have z := (spatial_rows C).mpr all
      rw [diagonal_form C h] at z
      simp at z
      exact eq (by linarith)

theorem minimal_readout (law : WeightLaw D J β) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (hc : 0 < c) {a : ℝ} (ha : 0 < a) (active : 0 < power C) (bal : Balanced C)
    (sign : 0 ≤ β) (budget : n ≤ 3) {S : Vec 4 → FrameTensor}
    (readout : WeightedReadout C start D depth c a S) (cons : Continuity C c a S) :
    n = 3 ∧ (form C).rank = 3 ∧ (∀ i, C.row i 0 = 0) ∧
      (∀ x : ℝ, 0 < x → J x = x) ∧ FrameLaw D := by
  have bound := rank_budget C
  rcases rank_cases C start law deep hc ha active bal sign readout cons with
    ⟨rank,_,rows⟩ | ⟨rank,_⟩
  · have w := weight_selected C start law deep hc ha active bal rows readout cons
    exact ⟨by omega,rank,rows,w.2⟩
  · omega

def spatialBlock := (weightedRows C).submatrix id Fin.succ

theorem spatial_gram (bal : Balanced C) (rows : ∀ i, C.row i 0 = 0) :
    (spatialBlock C)ᵀ * spatialBlock C = power C • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨b,h⟩ := bal
  have z := (spatial_rows C).mpr rows
  rw [diagonal_form C h] at z
  simp at z
  ext i j
  change ((weightedRows C)ᵀ * weightedRows C) i.succ j.succ = _
  rw [gram,diagonal_form C h]
  simp [Matrix.diagonal_apply,Matrix.one_apply,sub_eq_zero.mp z]

/-- At the minimum row count, the entropy-weighted spatial couplings
are mutually orthogonal and have the same squared length. -/
theorem minimal_axes (B : Design 4 3) (active : 0 < power B) (bal : Balanced B)
    (rows : ∀ i, B.row i 0 = 0) :
    spatialBlock B * (spatialBlock B)ᵀ = power B • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have left : ((power B)⁻¹ • (spatialBlock B)ᵀ) * spatialBlock B = 1 := by
    rw [Matrix.smul_mul,spatial_gram B bal rows,inv_smul_smul₀ active.ne']
  have right := mul_eq_one_comm.mp left
  rw [Matrix.mul_smul] at right
  exact (inv_smul_eq_iff₀ active.ne').mp right

/-- Starting with the area and clock tests, recover the active chart,
the spatial axes and ordinary frame transport at minimum probe count.
The orientation and four-dimensional chart are inputs. -/
theorem three_probe_field (B : Design 4 3) (initial : Fin 3 → LadderState ℕ)
    (law : WeightLaw D J β) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) (active : 0 < power B) (sign : 0 ≤ β)
    (f : Profile) (init : f.1 0 = 0) (fit : Fits B initial depth η c f)
    (clock : ∃ R, Affine.OnRay f R ∧ Affine.Endless R)
    {S : Vec 4 → FrameTensor}
    (readout : WeightedReadout B initial D depth c (f.d1.1 0) S)
    (cons : Continuity B c (f.d1.1 0) S) :
    f = linear (rate B η c) ∧ (∀ i, B.row i 0 = 0) ∧
    spatialBlock B * (spatialBlock B)ᵀ = power B • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (∀ x : ℝ, 0 < x → J x = x) ∧ ReadsFlux B initial depth c (rate B η c) S ∧
    ∀ x : Vec 4, einsteinL f 0 x = couplingConstant (modes B).ħ η • S x := by
  obtain ⟨bal,rfl⟩ := (select B initial deep he hc active f init).mp ⟨fit,clock⟩
  rw [first] at readout cons
  have ha : 0 < rate B η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  obtain ⟨_,_,rows,j,fr⟩ := minimal_readout B initial law deep hc ha active bal sign
    le_rfl readout cons
  have obs : FromVariation B initial depth c (rate B η c) S := by
    intro x
    obtain ⟨A,h,v⟩ := readout x
    exact ⟨A,h,(response_iff fr A _).mp v⟩
  exact ⟨rfl,rows,minimal_axes B active bal rows,j,
    (variation_field B initial deep he hc active bal obs cons).2⟩

theorem time_only_slope (law : WeightLaw D J β) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (hc : 0 < c) {a : ℝ} (ha : 0 < a) (active : 0 < power C)
    (timeOnly : form C = power C • e00 4) {S : Vec 4 → FrameTensor}
    (readout : WeightedReadout C start D depth c a S) (cons : Continuity C c a S) :
    β = -1 := by
  have h : form C = (0 : ℝ) • minkowskiMatrix 4 + power C • e00 4 := by
    simpa using timeOnly
  have e := slope_relation C start law deep hc ha h readout cons
  apply mul_right_cancel₀ active.ne'
  linarith

/-- Probe count measures rows, not their internal word lengths. -/
def FeasibleCount (depth : ℝ → ℕ) (η c : ℝ) (m : ℕ) :=
  ∃ (B : Design 4 m) (initial : Fin m → LadderState ℕ)
    (L : FrameTensor → FrameTensor → ℝ) (w : ℝ → ℝ) (s : ℝ) (S : Vec 4 → FrameTensor),
    WeightLaw L w s ∧ 0 ≤ s ∧ 0 < power B ∧ Balanced B ∧
    WeightedReadout B initial L depth c (rate B η c) S ∧ Continuity B c (rate B η c) S

theorem least_count (initial : Fin 3 → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c) (r : ℕ) :
    IsLeast {m | FeasibleCount depth η c m} 3 ∧
    (form (triad r)).rank = 3 := by
  obtain ⟨h,pos⟩ := triad_form r
  have bal : Balanced (triad r) := ⟨_,h⟩
  have rows : ∀ i, (triad r).row i 0 = 0 := by
    intro i
    simp [triad,basisVec]
  obtain ⟨S,obs,cons⟩ :=
    (weight_iff (triad r) initial weight_example deep he hc pos bal rows).mpr (fun _ _ => rfl)
  refine ⟨⟨⟨triad r,initial,densityAt,id,1,S,weight_example,zero_le_one,pos,bal,obs,cons⟩,?_⟩,?_⟩
  · rintro m ⟨B,init,L,w,s,U,law,sign,active,balance,readout,continuous⟩
    have ha : 0 < rate B η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
    have bound := rank_budget B
    rcases rank_cases B init law deep hc ha active balance sign readout continuous with
      ⟨rank,_⟩ | ⟨rank,_⟩ <;> omega
  · rw [balanced_rank _ h]
    simp [pos.ne']

#print axioms light
#print axioms normalized
#print axioms nonneg
#print axioms cone
#print axioms measured
#print axioms square
#print axioms criterion
#print axioms select
#print axioms flux_limit
#print axioms field_eq
#print axioms spatial
#print axioms example_array
#print axioms realization
#print axioms ambiguity
#print axioms shifted_density
#print axioms shifted_continuity
#print axioms conserved_shift
#print axioms reconstruction
#print axioms calibrated
#print axioms joint
#print axioms all_probes
#print axioms same_flux
#print axioms offset
#print axioms continuity_test
#print axioms raw_fails
#print axioms trace_test
#print axioms triad_form
#print axioms triad_unique
#print axioms four_fails
#print axioms triad_solution
#print axioms path_det
#print axioms metric_derivative
#print axioms polarized
#print axioms variation_iff
#print axioms measured_variation
#print axioms observed_iff
#print axioms from_variation_iff
#print axioms spatial_rows
#print axioms variation_continuity
#print axioms variation_field
#print axioms spatial_iff_solution
#print axioms triad_variation
#print axioms frame_det
#print axioms frame_trace
#print axioms frame_update
#print axioms path_frame
#print axioms reflection
#print axioms transport_null
#print axioms flat_null
#print axioms flat_trace
#print axioms density_law
#print axioms frame_unique
#print axioms path_unique
#print axioms response_iff
#print axioms frame_solution
#print axioms weight_example
#print axioms adjusted_law
#print axioms weighted_path
#print axioms weighted_derivative
#print axioms weighted_response
#print axioms weight_global
#print axioms weight_selected
#print axioms weight_field
#print axioms weight_iff
#print axioms double_law
#print axioms double_response
#print axioms four_double
#print axioms gram
#print axioms rank_budget
#print axioms diagonal_form
#print axioms balanced_rank
#print axioms diagonal_nonneg
#print axioms slope_relation
#print axioms rank_cases
#print axioms minimal_readout
#print axioms spatial_gram
#print axioms minimal_axes
#print axioms three_probe_field
#print axioms time_only_slope
#print axioms least_count
end
end Unification.RegistrationCore.ThermalDigits.ContactGeometry
