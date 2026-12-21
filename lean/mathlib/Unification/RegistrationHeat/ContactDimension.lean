import Unification.RegistrationHeat.ContactField

/-!
# Dimension dependence of the spatial contact construction

Here m counts spatial directions. The row count n and the extra contact
word length r are separate parameters. The chart has m+1 coordinates.
-/

namespace Unification.RegistrationCore.ThermalDigits.ContactDimension

open Geometry Geometry.ConformalTime Response Jacobson Matrix Filter Topology
open InfiniteLadder ContactField Conformal

noncomputable section

variable {m n : ℕ}

def spatialMetric (m : ℕ) := minkowskiMatrix (m+1) + e00 (m+1)

theorem spatial_entry (i j : Fin m) :
    spatialMetric m i.succ j.succ = if i = j then 1 else 0 := by
  simp [spatialMetric,minkowskiMatrix,Matrix.diagonal_apply,e00,ConformalFRW.δ]

def response (B : Design (m+1) n) := (modes B).form (modes B).entropyWeight

/-- A nonzero spatial block already requires at least m rows if that
block is a scalar multiple of the identity. -/
theorem row_bound (B : Design (m+1) n) {p : ℝ} (hp : 0 < p)
    (block : ∀ i j : Fin m, response B i.succ j.succ = if i = j then p else 0) : m ≤ n := by
  let U : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => B.row i j.succ
  let V : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun j i =>
    (modes B).entropyWeight i * B.row i j.succ
  have gram : V * U = p • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    have e : (V * U) i j = response B i.succ j.succ := by
      rw [Matrix.mul_apply,response,ArrayData.form,Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp only [V,U,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,mul_assoc]
      rfl
    rw [e,block]
    simp [Matrix.one_apply]
  have inv : (p⁻¹ • V) * U = 1 := by rw [Matrix.smul_mul,gram,inv_smul_smul₀ hp.ne']
  have bound := (Matrix.rank_mul_le_left (p⁻¹ • V) U).trans (Matrix.rank_le_width _)
  simpa only [inv,Matrix.rank_one,Fintype.card_fin] using bound

def axes (m r : ℕ) : Design (m+1) m where
  ħ := 1
  κ := 1
  hp := one_pos
  kp := one_pos
  extra _ := r
  row i := basisVec i.succ

def weight (r : ℕ) := (modes (axes 1 r)).entropyWeight 0

theorem weight_pos (r : ℕ) : 0 < weight r := (modes (axes 1 r)).positive_weight 0

theorem axes_form (m r : ℕ) : response (axes m r) = weight r • spatialMetric m := by
  have row (i : Fin m) : (modes (axes m r)).row i = basisVec i.succ := rfl
  have wt (i : Fin m) : (modes (axes m r)).entropyWeight i = weight r := rfl
  ext i j
  simp only [response,ArrayData.form,row,wt,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,vecMulVec_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [basisVec,Pi.single_apply,spatialMetric,minkowskiMatrix,Matrix.diagonal_apply,
      e00,ConformalFRW.δ,show ∀ i : Fin m, (0 : Fin (m+1)) ≠ i.succ from fun i => (Fin.succ_ne_zero i).symm,mul_ite]

def slope (m r : ℕ) (η c : ℝ) := Real.sqrt (weight r / (((m : ℝ) - 1) * η * c))

variable {η c : ℝ}

theorem scale (hm : 2 ≤ m) (r : ℕ) (he : 0 < η) (hc : 0 < c) :
    ((m : ℝ) - 1) * η * c * slope m r η c ^ 2 = weight r := by
  have h : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have := weight_pos r
  rw [slope,Real.sq_sqrt (by positivity)]
  field_simp

theorem curvature (hm : 2 ≤ m) (r : ℕ) (he : 0 < η) (hc : 0 < c) (x : Vec (m+1)) :
    (η*c) • Rhat (linear (slope m r η c)) x =
      Real.exp (-2*(slope m r η c*x 0)) • response (axes m r) := by
  rw [Rhat_eq,first,second,axes_form,spatialMetric,← scale hm r he hc]
  simp only [linear,Nat.cast_add,Nat.cast_one,zero_add,sub_zero,smul_add,smul_smul]
  congr 2 <;> ring

def probeAt (a : ℝ) (x k : Vec (m+1)) := Real.exp (-(a*x 0)) • k

def raw (r : ℕ) (c a : ℝ) (x : Vec (m+1)) :=
  ((modes (axes m r)).temperature / ((modes (axes m r)).κ * c)) •
    (Real.exp (-2*(a*x 0)) • response (axes m r))

def stress (r : ℕ) (c a : ℝ) (x : Vec (m+1)) :=
  raw r c a x - (1/2 * minkowskiTrace (raw r c a x)) • minkowskiMatrix (m+1)

theorem field (hm : 2 ≤ m) (r : ℕ) (he : 0 < η) (hc : 0 < c) (x : Vec (m+1)) :
    einsteinL (linear (slope m r η c)) 0 x =
      couplingConstant (modes (axes m r)).ħ η • stress r c (slope m r η c) x := by
  have e : couplingConstant (modes (axes m r)).ħ η • raw r c (slope m r η c) x =
      Rhat (linear (slope m r η c)) x := by
    rw [raw,← curvature hm r he hc,smul_smul,smul_smul]
    have := (modes (axes m r)).hp
    have := (modes (axes m r)).kp
    rw [couplingConstant,ArrayData.temperature]
    convert one_smul ℝ (Rhat (linear (slope m r η c)) x) using 2
    field_simp
  rw [einsteinL,zero_smul,add_zero,← e,stress,smul_sub,smul_smul,
    minkowskiTrace,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  rw [mul_left_comm (1/2 : ℝ)]
  rfl

variable (r : ℕ) (initial : Fin m → LadderState ℕ) {depth : ℝ → ℕ}

theorem contacts (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c)
    (a : ℝ) (x k : Vec (m+1)) :
    let B := axes m r
    let D := modes B
    Tendsto (arraySignal D initial B.extra depth (probeAt a x k)) (𝓝[≠] 0)
      (𝓝 (k ⬝ᵥ ((Real.exp (-2*(a*x 0)) • response B) *ᵥ k))) ∧
    Tendsto (arrayFlux D initial B.extra depth (probeAt a x k)) (𝓝[≠] 0)
      (𝓝 ((D.κ*c) * (k ⬝ᵥ (raw r c a x *ᵥ k)))) := by
  intro B D
  have limits := settled D initial B.extra (fun _ => 0)
    (design_limit B (fun _ => 0)) depth (probeAt a x k)
  rw [limits.1,limits.2,direct_energy]
  have u := direct_limit D initial deep (probeAt a x k)
  have w := ContactField.energy_limit D initial deep (probeAt a x k)
  rw [ArrayData.first_law] at w
  have eq : probeAt a x k ⬝ᵥ (D.form D.entropyWeight *ᵥ probeAt a x k) =
      k ⬝ᵥ ((Real.exp (-2*(a*x 0)) • response B) *ᵥ k) := by
    rw [probeAt,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
      smul_eq_mul,smul_eq_mul,← mul_assoc,← Real.exp_add,
      show -(a*x 0) + -(a*x 0) = -2*(a*x 0) by ring,Matrix.smul_mulVec,
      dotProduct_smul,smul_eq_mul]
    rfl
  rw [eq] at u w
  refine ⟨u,?_⟩
  rw [raw,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,← mul_assoc,
    mul_div_cancel₀ _ (mul_pos D.kp hc).ne']
  exact w

theorem horizon (hm : 2 ≤ m) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) (x k : Vec (m+1)) (hk : IsNull k) :
    let B := axes m r
    let D := modes B
    let a := slope m r η c
    Tendsto (arraySignal D initial B.extra depth (probeAt a x k)) (𝓝[≠] 0)
      (𝓝 (η * congruenceDeltaA (ConformallyFlat.congruences (lift (linear a)) x) c k)) ∧
    Tendsto (arrayFlux D initial B.extra depth (probeAt a x k)) (𝓝[≠] 0)
      (𝓝 ((D.κ*c) * (k ⬝ᵥ (stress r c a x *ᵥ k)))) := by
  intro B D a
  obtain ⟨u,w⟩ := contacts r initial deep hc a x k
  rw [ConformallyFlat.deltaA_from_congruence _ _ _ _ hk]
  change Tendsto _ _ (𝓝 (η * (c * (k ⬝ᵥ (Rhat (linear a) x *ᵥ k))))) ∧ _
  rw [← curvature hm r he hc,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_assoc] at u
  rw [stress,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,dotProduct_smul,
    ← minkowskiForm,hk.1,smul_zero,sub_zero]
  exact ⟨u,w⟩

def amplitude (m r : ℕ) (c a t : ℝ) :=
  (modes (axes m r)).temperature / ((modes (axes m r)).κ * c) *
    Real.exp (-2*(a*t)) * weight r

theorem fluid (c a : ℝ) (x : Vec (m+1)) :
    stress r c a x =
      ((1 - (m : ℝ)/2) * amplitude m r c a (x 0)) • minkowskiMatrix (m+1) +
      amplitude m r c a (x 0) • e00 (m+1) := by
  rw [stress,raw,axes_form,spatialMetric,smul_smul,smul_smul,smul_add,minkowskiTrace_comb]
  ext i j
  simp [amplitude]
  ring

theorem pressure (hc : 0 < c) (a : ℝ) (x : Vec (m+1)) (i : Fin m) :
    stress r c a x i.succ i.succ < 0 ↔ 3 ≤ m := by
  have hp := (modes (axes m r)).hp
  have kp := (modes (axes m r)).kp
  have hw := weight_pos r
  have pos : 0 < amplitude m r c a (x 0) := by
    unfold amplitude ArrayData.temperature
    positivity
  rw [fluid]
  simp [minkowskiMatrix,e00,ConformalFRW.δ]
  rw [← zero_mul (amplitude m r c a (x 0)),mul_lt_mul_iff_left₀ pos]
  have e : 1 - (m : ℝ)/2 < 0 ↔ (2 : ℝ) < m := by constructor <;> intro h <;> linarith
  rw [e]
  exact_mod_cast (show 2 < m ↔ 3 ≤ m by omega)

theorem continuity (c a : ℝ) (x v : Vec (m+1)) (t : ℝ) :
    HasDerivAt (fun u : ℝ => stress r c a (x + u • v) 0 0)
      (-(m : ℝ) * a * amplitude m r c a ((x + t • v) 0) * v 0) t := by
  have rho (y : Vec (m+1)) : stress r c a y 0 0 =
      (m : ℝ)/2 * amplitude m r c a (y 0) := by
    rw [fluid]
    simp [minkowskiMatrix,e00,ConformalFRW.δ]
    ring
  simp only [rho,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have line := ((hasDerivAt_id' t).mul_const (v 0)).const_add (x 0)
  have e := ((((line.const_mul a).const_mul (-2)).exp.const_mul
    ((modes (axes m r)).temperature / ((modes (axes m r)).κ * c))).mul_const (weight r))
  unfold amplitude
  convert e.const_mul ((m : ℝ)/2) using 1
  ring

/-- The Einstein tensor determines Ricci for dimension above two. -/
def reverse (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) :=
  A - (1/2 * minkowskiTrace A) • minkowskiMatrix (m+1)

theorem reverse_injective (hm : 2 ≤ m) :
    Function.Injective (reverse (m := m)) := by
  intro A B e
  have tr (M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) :
      minkowskiTrace (reverse M) = (1 - ((m : ℝ)+1)/2) * minkowskiTrace M := by
    unfold reverse
    rw [minkowskiTrace,Matrix.mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.trace_smul,
      smul_eq_mul,minkowskiMatrix_mul_self,Matrix.trace_one,Fintype.card_fin]
    unfold minkowskiTrace
    push_cast
    ring
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have z := congrArg minkowskiTrace e
  rw [tr,tr] at z
  have u := mul_left_cancel₀ (show (1 - ((m : ℝ)+1)/2) ≠ 0 by linarith) z
  unfold reverse at e
  rw [u] at e
  exact sub_left_inj.mp e

/-- At the origin, the positive scale L absorbs the contact and gravity
constants. No spatial restriction is imposed on the input rows. -/
def OriginField (B : Design (m+1) n) (a L : ℝ) :=
  einsteinL (linear a) 0 (0 : Vec (m+1)) = L • reverse (response B)

theorem origin_rank (hm : 2 ≤ m) (B : Design (m+1) n) {a L : ℝ}
    (ha : 0 < a) (hl : 0 < L) (eq : OriginField B a L) : m ≤ n := by
  have ric : Rhat (linear a) (0 : Vec (m+1)) = L • response B := by
    apply reverse_injective hm
    unfold OriginField einsteinL at eq
    rw [zero_smul,add_zero] at eq
    rw [reverse,eq,reverse,reverse,smul_sub,smul_smul,minkowskiTrace,minkowskiTrace,
      Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_left_comm (1/2 : ℝ)]
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have p : 0 < ((m : ℝ) - 1) * a^2 / L :=
    div_pos (mul_pos (by linarith) (by positivity)) hl
  apply row_bound B p
  intro i j
  have e := congrArg (fun M => M i.succ j.succ) ric
  rw [Rhat_eq,first,second] at e
  simp [linear,minkowskiMatrix,Matrix.diagonal_apply,e00,ConformalFRW.δ] at e
  split_ifs at e ⊢
  · apply (eq_div_iff hl.ne').mpr
    linarith
  · exact (mul_eq_zero.mp e.symm).resolve_left hl.ne'

theorem dimension_selected (hm : 2 ≤ m) (B : Design (m+1) n) {a L : ℝ}
    (ha : 0 < a) (hl : 0 < L) (eq : OriginField B a L)
    (budget : n ≤ 3) (i : Fin m)
    (negative : reverse (response B) i.succ i.succ < 0) : m = 3 ∧ n = 3 := by
  have bound := origin_rank hm B ha hl eq
  have neg := mul_neg_of_pos_of_neg hl negative
  change (L • reverse (response B)) i.succ i.succ < 0 at neg
  rw [← eq,einsteinL_ii _ _ _ (Fin.succ_ne_zero i),first,second] at neg
  have ne : m ≠ 2 := by
    intro e
    subst m
    norm_num at neg
  omega

theorem axes_origin (hm : 2 ≤ m) (he : 0 < η) (hc : 0 < c) :
    OriginField (axes m r) (slope m r η c) ((η*c)⁻¹) := by
  have e := curvature hm r he hc (0 : Vec (m+1))
  simp only [Pi.zero_apply,mul_zero,Real.exp_zero,one_smul] at e
  unfold OriginField
  rw [← e,reverse,minkowskiTrace,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    mul_left_comm (1/2 : ℝ),← smul_smul (η*c),← smul_sub,inv_smul_smul₀ (by positivity)]
  rw [einsteinL,zero_smul,add_zero]
  rfl

theorem axes_pressure (i : Fin m) :
    reverse (response (axes m r)) i.succ i.succ < 0 ↔ 3 ≤ m := by
  rw [reverse,axes_form,spatialMetric,smul_add,minkowskiTrace_comb]
  simp [minkowskiMatrix,e00,ConformalFRW.δ]
  have hw := weight_pos r
  have e : 3 ≤ m ↔ (2 : ℝ) < m := by exact_mod_cast (show 3 ≤ m ↔ 2 < m by omega)
  have cmp : 2 * weight r < (m : ℝ) * weight r ↔ (2 : ℝ) < m := mul_lt_mul_iff_left₀ hw
  rw [e,← cmp]
  constructor <;> intro h <;> linarith

/-- The selected dimension is attained, and dropping the pressure
test allows two spatial directions at the same upper budget. -/
theorem examples (he : 0 < η) (hc : 0 < c) :
    (OriginField (axes 3 r) (slope 3 r η c) ((η*c)⁻¹) ∧
      reverse (response (axes 3 r)) 1 1 < 0) ∧
    (OriginField (axes 2 r) (slope 2 r η c) ((η*c)⁻¹) ∧
      ¬ reverse (response (axes 2 r)) 1 1 < 0) := by
  exact ⟨⟨axes_origin r (by decide) he hc,(axes_pressure r (0 : Fin 3)).mpr (by decide)⟩,
    axes_origin r (by decide) he hc,mt (axes_pressure r (0 : Fin 2)).mp (by decide)⟩

theorem realization (hm : 2 ≤ m) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) :
    let B := axes m r
    let D := modes B
    let a := slope m r η c
    (∀ x k : Vec (m+1), IsNull k →
      Tendsto (arraySignal D initial B.extra depth (probeAt a x k)) (𝓝[≠] 0)
        (𝓝 (η * congruenceDeltaA (ConformallyFlat.congruences (lift (linear a)) x) c k)) ∧
      Tendsto (arrayFlux D initial B.extra depth (probeAt a x k)) (𝓝[≠] 0)
        (𝓝 ((D.κ*c) * (k ⬝ᵥ (stress r c a x *ᵥ k))))) ∧
    (∀ x v : Vec (m+1), ∀ t : ℝ, HasDerivAt (fun u : ℝ => stress r c a (x + u • v) 0 0)
      (-(m : ℝ) * a * amplitude m r c a ((x + t • v) 0) * v 0) t) ∧
    ∀ x : Vec (m+1), einsteinL (linear a) 0 x =
      couplingConstant D.ħ η • stress r c a x :=
  ⟨horizon r initial hm deep he hc,continuity r _ _,field hm r he hc⟩

#print axioms spatial_entry
#print axioms row_bound
#print axioms weight_pos
#print axioms axes_form
#print axioms scale
#print axioms curvature
#print axioms field
#print axioms contacts
#print axioms horizon
#print axioms fluid
#print axioms pressure
#print axioms continuity
#print axioms reverse_injective
#print axioms origin_rank
#print axioms dimension_selected
#print axioms axes_origin
#print axioms axes_pressure
#print axioms examples
#print axioms realization
end
end Unification.RegistrationCore.ThermalDigits.ContactDimension
