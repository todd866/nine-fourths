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
end
end Unification.RegistrationCore.ThermalDigits.ContactGeometry
