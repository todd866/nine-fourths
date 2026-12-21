import Unification.RegistrationHeat.ContactField
import Unification.RegistrationHeat.RecordRecovery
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

/-! ### Comoving response at fixed external drive

Use a unit coordinate cell with physical volume exp(m a t). Its local
drive is redshifted, and the contact depth is evaluated at that drive.
The volume multiplier models a homogeneous density of probes.
-/

def volume (m : ℕ) (a t : ℝ) := Real.exp (a*t) ^ m

def drive (a ε t : ℝ) := ε * Real.exp (-(a*t))

variable (B : Design (m+1) n) (start : Fin n → LadderState ℕ)

def cellInfo (depth : ℝ → ℕ) (i : Fin m) (a ε t : ℝ) :=
  volume m a t * ∑ j, CutStationarity.mutualInfo
    (signJoint (start j) ((modes B).valid j).1 (B.extra j+2) (depth (drive a ε t))
      (drive a ε t * ((modes B).row j ⬝ᵥ basisVec i.succ)))

theorem cell_identity (depth : ℝ → ℕ) (i : Fin m) (a ε t : ℝ) (hε : 0 < ε) :
    cellInfo B start depth i a ε t =
      Real.exp ((((m : ℝ) - 2) * a)*t) *
      (ε^2 * arraySignal (modes B) start B.extra depth (basisVec i.succ) (drive a ε t)) := by
  have pos : 0 < drive a ε t := mul_pos hε (Real.exp_pos _)
  have e : volume m a t * drive a ε t ^ 2 = Real.exp ((((m : ℝ) - 2) * a)*t) * ε^2 := by
    rw [volume,drive,mul_pow,← Real.exp_nat_mul,sq (Real.exp _),← Real.exp_add,
      mul_left_comm,← Real.exp_add, mul_comm]
    congr 2
    ring
  rw [← mul_assoc,← e,cellInfo,arraySignal,← Finset.sum_div]
  field_simp

theorem drive_limit {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (drive a ε) atTop (𝓝[≠] 0) := by
  have e := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop ha)).const_mul ε
  rw [mul_zero] at e
  exact tendsto_nhdsWithin_iff.mpr ⟨e,Eventually.of_forall fun _ =>
    (mul_pos hε (Real.exp_pos _)).ne'⟩

theorem cell_limit (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (fun t => cellInfo B start depth i a ε t /
      Real.exp ((((m : ℝ) - 2) * a)*t)) atTop
      (𝓝 (ε^2 * response B i.succ i.succ)) := by
  have e := direct_limit (modes B) start deep (basisVec i.succ)
  rw [basisVec_dotProduct_mulVec] at e
  have eq : (fun t => cellInfo B start depth i a ε t /
      Real.exp ((((m : ℝ) - 2) * a)*t)) =
      fun t => ε^2 * directEntropy (modes B) start depth (basisVec i.succ) (drive a ε t) := by
    funext t
    rw [cell_identity B start depth i a ε t hε,
      (settled (modes B) start B.extra (fun _ => 0)
        (design_limit B (fun _ => 0)) depth _).1,mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rw [eq]
  exact (e.comp (drive_limit ha hε)).const_mul _

theorem growth_iff (hm : 2 ≤ m) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (active : 0 < response B i.succ i.succ) :
    Tendsto (cellInfo B start depth i a ε) atTop atTop ↔ 3 ≤ m := by
  have lim := cell_limit B start deep i ha hε
  constructor
  · intro grow
    by_contra! h
    have e : m = 2 := by omega
    subst m
    norm_num at lim
    exact not_tendsto_atTop_of_tendsto_nhds lim grow
  · intro h
    have p : 0 < ((m : ℝ) - 2) * a := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast h
      exact mul_pos (by linarith) ha
    have up := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop p)
    have prod := up.atTop_mul_pos (mul_pos (pow_pos hε 2) active) lim
    simpa [Function.comp_def,mul_div_cancel₀ _ (Real.exp_pos _).ne'] using prod

/-- Energy in the same unit coordinate cell, evaluated from the
trace-reversed source of the equal spatial probes. -/
def cellEnergy (m r : ℕ) (c a t : ℝ) :=
  volume m a t * stress r c a (fun _ : Fin (m+1) => t) 0 0

def energyFactor (m r : ℕ) (c : ℝ) :=
  (m : ℝ)/2 * ((modes (axes m r)).temperature / ((modes (axes m r)).κ * c)) * weight r

theorem energy_formula (m : ℕ) (c a t : ℝ) :
    cellEnergy m r c a t = Real.exp ((((m : ℝ) - 2) * a)*t) * energyFactor m r c := by
  have rho : stress r c a (fun _ : Fin (m+1) => t) 0 0 =
      (m : ℝ)/2 * amplitude m r c a t := by
    rw [fluid]
    simp [minkowskiMatrix,e00,ConformalFRW.δ]
    ring
  rw [cellEnergy,rho,volume,← Real.exp_nat_mul,amplitude,energyFactor,
    show (((m : ℝ) - 2) * a)*t = m*(a*t) + -2*(a*t) by ring,Real.exp_add]
  ring

theorem energy_pos (hm : 2 ≤ m) (hc : 0 < c) : 0 < energyFactor m r c := by
  have := (modes (axes m r)).hp
  have := (modes (axes m r)).kp
  have := weight_pos r
  have : 0 < m := by omega
  unfold energyFactor ArrayData.temperature
  positivity

theorem info_energy (hm : 2 ≤ m) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) (hc : 0 < c) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (fun t => cellInfo (axes m r) initial depth i a ε t / cellEnergy m r c a t)
      atTop (𝓝 (ε^2 * weight r / energyFactor m r c)) := by
  have lim := cell_limit (axes m r) initial deep i ha hε
  rw [axes_form,Matrix.smul_apply,spatial_entry,ite_eq_left rfl,smul_eq_mul,mul_one] at lim
  simp only [energy_formula,← div_div]
  have := energy_pos r hm hc
  exact lim.div_const _

/-- A design is eligible if the calibrated field equation holds at the
origin and one active spatial test gives unbounded cell information. -/
def Eligible (depth : ℝ → ℕ) (η c ε : ℝ) (m n : ℕ) :=
  2 ≤ m ∧ ∃ (B : Design (m+1) n) (start : Fin n → LadderState ℕ) (a : ℝ) (i : Fin m),
    0 < a ∧ OriginField B a ((η*c)⁻¹) ∧ 0 < response B i.succ i.succ ∧
    Tendsto (cellInfo B start depth i a ε) atTop atTop

variable {ε : ℝ}

theorem feasible_bounds (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) (hε : 0 < ε) (ok : Eligible depth η c ε m n) :
    3 ≤ m ∧ m ≤ n := by
  obtain ⟨hm,B,start,a,i,ha,eq,active,grow⟩ := ok
  exact ⟨(growth_iff B start hm deep i ha hε active).mp grow,
    origin_rank hm B ha (by positivity) eq⟩

include r initial in
theorem axes_feasible (deep : Tendsto depth (𝓝[≠] 0) atTop) (hm : 3 ≤ m)
    (he : 0 < η) (hc : 0 < c) (hε : 0 < ε) : Eligible depth η c ε m m := by
  have h : 2 ≤ m := by omega
  have a : 0 < slope m r η c := by
    have d : (3 : ℝ) ≤ m := by exact_mod_cast hm
    exact Real.sqrt_pos.mpr (div_pos (weight_pos r)
      (mul_pos (mul_pos (by linarith) he) hc))
  let i : Fin m := ⟨0,by omega⟩
  have active : 0 < response (axes m r) i.succ i.succ := by
    rw [axes_form,Matrix.smul_apply,spatial_entry,ite_eq_left rfl,smul_eq_mul,mul_one]
    exact weight_pos r
  exact ⟨h,axes m r,initial,_,i,a,axes_origin r h he hc,active,
    (growth_iff _ initial h deep i a hε active).mpr hm⟩

include r in
theorem optimum (init : Fin 3 → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c) (hε : 0 < ε) :
    IsLeast {k | ∃ d, Eligible depth η c ε d k} 3 ∧
    ∀ d k, Eligible depth η c ε d k →
      (IsLeast {j | ∃ l, Eligible depth η c ε l j} k ↔ d = 3 ∧ k = 3) := by
  have least : IsLeast {k | ∃ d, Eligible depth η c ε d k} 3 := by
    refine ⟨⟨3,axes_feasible r init deep le_rfl he hc hε⟩,?_⟩
    rintro k ⟨d,h⟩
    have e := feasible_bounds deep he hc hε h
    exact e.1.trans e.2
  refine ⟨least,?_⟩
  intro d k ok
  have bounds := feasible_bounds deep he hc hε ok
  constructor
  · intro best
    have eq := best.unique least
    omega
  · rintro ⟨_,rfl⟩
    exact least

/-- With a fixed population the summed local reading tends to zero.
The cell growth criterion relies on replenishing the probe density. -/
theorem fixed_population (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (N : ℕ) :
    Tendsto (fun t => N * (cellInfo B start depth i a ε t / volume m a t)) atTop (𝓝 0) := by
  have lim := cell_limit B start deep i ha hε
  have decay := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (mul_pos (by norm_num : (0 : ℝ) < 2) ha))
  have p := (decay.mul lim).const_mul (N : ℝ)
  rw [zero_mul,mul_zero] at p
  apply p.congr'
  filter_upwards with t
  change (N : ℝ) * (Real.exp (-(2*a*t)) *
    (cellInfo B start depth i a ε t / Real.exp ((((m : ℝ) - 2) * a)*t))) = _
  rw [volume,← Real.exp_nat_mul,show (((m : ℝ) - 2)*a)*t = m*(a*t) + -(2*a*t) by ring,
    Real.exp_add]
  field_simp

theorem growth_pressure (hm : 2 ≤ m) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) (hc : 0 < c) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (x : Vec (m+1)) :
    Tendsto (cellInfo (axes m r) initial depth i a ε) atTop atTop ↔
      stress r c a x i.succ i.succ < 0 := by
  have active : 0 < response (axes m r) i.succ i.succ := by
    rw [axes_form,Matrix.smul_apply,spatial_entry,ite_eq_left rfl,smul_eq_mul,mul_one]
    exact weight_pos r
  rw [growth_iff _ initial hm deep i ha hε active,pressure r hc]

/-! ### Integer populations and the supply requirement -/

/-- Separate the first N slots from an existing reserve, retaining the tail. -/
def allocate (X : Type) (N : ℕ) : (ℕ → X) ≃ (Fin N → X) × (ℕ → X) :=
  (Equiv.arrowCongr (finSumNatEquiv N).symm (Equiv.refl X)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem allocated {X : Type} (N : ℕ) (s : ℕ → X) (i : Fin N) (j : ℕ) :
    (allocate X N s).1 i = s i.val ∧ (allocate X N s).2 j = s (N+j) := ⟨rfl,rfl⟩

/-- Repartition the same reserve at a different population. -/
def resize (X : Type) (N M : ℕ) :=
  (allocate X N).symm.trans (allocate X M)

theorem pool_cycle {X : Type} (N M K : ℕ) (p : (Fin N → X) × (ℕ → X)) :
    resize X M K (resize X N M p) = resize X N K p ∧
    resize X M N (resize X N M p) = p := by
  simp [resize]

def count (m : ℕ) (a t : ℝ) := ⌊volume m a t⌋₊

theorem fill (hm : 2 ≤ m) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => (count m a t : ℝ) / volume m a t) atTop (𝓝 1) := by
  have p : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have up : Tendsto (volume m a) atTop atTop := by
    unfold volume
    simp only [← Real.exp_nat_mul]
    exact Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop ha).const_mul_atTop p)
  exact tendsto_nat_floor_div_atTop.comp up

/-- Sum the individual readings from the allocated slots. No independence
claim is made about their joint state. -/
def batchInfo (s : ℕ → Fin n → LadderState ℕ) (N : ℝ → ℕ)
    (depth : ℝ → ℕ) (i : Fin m) (a ε t : ℝ) :=
  ∑ j : Fin (N t), cellInfo B ((allocate _ (N t) s).1 j) depth i a ε t / volume m a t

theorem batch_factor (N : ℝ → ℕ) (depth : ℝ → ℕ) (i : Fin m) (a ε t : ℝ) :
    batchInfo B (fun _ => start) N depth i a ε t =
      ((N t : ℝ) / volume m a t) * cellInfo B start depth i a ε t := by
  unfold batchInfo
  change (∑ _j : Fin (N t), cellInfo B start depth i a ε t / volume m a t) = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem integers_grow (hm : 2 ≤ m) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) {a : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (active : 0 < response B i.succ i.succ) :
    Tendsto (batchInfo B (fun _ => start) (count m a) depth i a ε) atTop atTop ↔ 3 ≤ m := by
  have lim := fill hm ha
  have eq (t : ℝ) := batch_factor B start (count m a) depth i a ε t
  constructor
  · intro up
    by_contra! h
    have e : m = 2 := by omega
    subst m
    have localLimit := cell_limit B start deep i ha hε
    norm_num at localLimit
    apply not_tendsto_atTop_of_tendsto_nhds (lim.mul localLimit)
    exact up.congr' (Eventually.of_forall eq)
  · intro h
    have up := (growth_iff B start hm deep i ha hε active).mpr h
    apply (up.atTop_mul_pos one_pos lim).congr'
    exact Eventually.of_forall fun t => by rw [eq,mul_comm]

/-- The population threshold depends on the redshift, even when the
schedule differs from one array per unit of physical volume. -/
theorem supply_iff (N : ℝ → ℕ) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) {a : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (active : 0 < response B i.succ i.succ) :
    Tendsto (batchInfo B (fun _ => start) N depth i a ε) atTop atTop ↔
      Tendsto (fun t => (N t : ℝ) / Real.exp (2*a*t)) atTop atTop := by
  let f (t : ℝ) := cellInfo B start depth i a ε t / Real.exp ((((m : ℝ)-2)*a)*t)
  have lim : Tendsto f atTop (𝓝 (ε^2 * response B i.succ i.succ)) :=
    cell_limit B start deep i ha hε
  have pos := mul_pos (pow_pos hε 2) active
  have eq (t : ℝ) : batchInfo B (fun _ => start) N depth i a ε t =
      ((N t : ℝ) / Real.exp (2*a*t)) * f t := by
    rw [batch_factor,volume,← Real.exp_nat_mul,
      show (m : ℝ)*(a*t) = 2*a*t + (((m : ℝ)-2)*a)*t by ring,Real.exp_add]
    unfold f
    ring
  constructor
  · intro up
    apply (up.atTop_mul_pos (inv_pos.mpr pos) (lim.inv₀ pos.ne')).congr'
    filter_upwards [lim.eventually (Ioi_mem_nhds pos)] with t ht
    rw [eq,mul_assoc,mul_inv_cancel₀ (show 0 < f t from ht).ne',mul_one]
  · intro up
    exact (up.atTop_mul_pos pos lim).congr' (Eventually.of_forall fun t => (eq t).symm)

/-- The modeled energy available per active array goes to zero. -/
theorem per_array (hm : 2 ≤ m) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => cellEnergy m r c a t / (count m a t : ℝ)) atTop (𝓝 0) := by
  have decay := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (mul_pos (by norm_num : (0 : ℝ) < 2) ha))
  have p := (decay.mul_const (energyFactor m r c)).div (fill hm ha) one_ne_zero
  rw [zero_mul,zero_div] at p
  apply p.congr'
  filter_upwards with t
  change Real.exp (-(2*a*t)) * energyFactor m r c /
    ((count m a t : ℝ) / volume m a t) = _
  rw [energy_formula,volume,← Real.exp_nat_mul,
    show (((m : ℝ) - 2)*a)*t = -(2*a*t) + m*(a*t) by ring,Real.exp_add,div_div_eq_mul_div]
  ring

theorem fixed_cost (hm : 2 ≤ m) (c : ℝ) {a cost : ℝ} (ha : 0 < a) (hcst : 0 < cost) :
    ∀ᶠ t in atTop, cellEnergy m r c a t < (count m a t : ℝ) * cost := by
  filter_upwards [(per_array r hm c ha).eventually (Iio_mem_nhds hcst),
    (fill hm ha).eventually (Ioi_mem_nhds one_pos)] with t h p
  have vp : 0 < volume m a t := pow_pos (Real.exp_pos _) _
  have cp := (div_pos_iff_of_pos_right vp).mp p
  rw [mul_comm]
  exact (div_lt_iff₀ cp).mp h

/-- Undo the quadratic normalization of the measured energy change,
then sum across the integer population with identical preparations. -/
def batchExchange (depth : ℝ → ℕ) (i : Fin m) (a ε t : ℝ) :=
  (count m a t : ℝ) * drive a ε t ^ 2 *
    arrayFlux (modes B) start B.extra depth (basisVec i.succ) (drive a ε t)

theorem exchange_limit (hm : 2 ≤ m) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) (hc : 0 < c) {a : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (fun t => batchExchange (axes m r) initial depth i a ε t /
      cellEnergy m r c a t) atTop (𝓝 (2 * c * ε^2 / (m : ℝ))) := by
  let B := axes m r
  let D := modes B
  have flow := ContactField.energy_limit D initial deep (basisVec i.succ)
  rw [← direct_energy,← (settled D initial B.extra (fun _ => 0)
    (design_limit B (fun _ => 0)) depth _).2,ArrayData.first_law,
    basisVec_dotProduct_mulVec,show D.form D.entropyWeight = response (axes m r) from rfl,axes_form,Matrix.smul_apply,spatial_entry,
    ite_eq_left rfl,smul_eq_mul,mul_one] at flow
  have p := ((fill hm ha).mul (flow.comp (drive_limit ha hε))).mul_const
    (ε^2 / energyFactor m r c)
  have hp := D.hp
  have kp := D.kp
  have ht : 0 < D.temperature := by unfold ArrayData.temperature; positivity
  have hw := weight_pos r
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have val : 1 * (D.temperature * weight r) * (ε^2 / energyFactor m r c) =
      2 * c * ε^2 / (m : ℝ) := by
    change 1 * (D.temperature * weight r) * (ε^2 /
      ((m : ℝ)/2 * (D.temperature / (1 * c)) * weight r)) = _
    field_simp
  rw [val] at p
  apply p.congr'
  filter_upwards with t
  simp only [Function.comp_apply,batchExchange,drive,energy_formula,volume,← Real.exp_nat_mul]
  rw [show (((m : ℝ) - 2)*a)*t = m*(a*t) + (-(a*t) + -(a*t)) by ring,
    Real.exp_add,Real.exp_add]
  field_simp
  rfl

theorem exchange_below (hm : 2 ≤ m) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) (hc : 0 < c) {a : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (small : 2 * c * ε^2 < m) :
    ∀ᶠ t in atTop, batchExchange (axes m r) initial depth i a ε t < cellEnergy m r c a t := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have bound : 2 * c * ε^2 / (m : ℝ) < 1 := (div_lt_one hm').mpr small
  filter_upwards [(exchange_limit r initial hm deep i hc ha hε).eventually
    (Iio_mem_nhds bound)] with t h
  have pos : 0 < cellEnergy m r c a t := by
    rw [energy_formula]
    exact mul_pos (Real.exp_pos _) (energy_pos r hm hc)
  exact (div_lt_one pos).mp h

/-- Replace volume weighting by the actual finite batch sum at every
time in the dimension optimization. -/
def BatchEligible (depth : ℝ → ℕ) (η c ε : ℝ) (m n : ℕ) :=
  2 ≤ m ∧ ∃ (B : Design (m+1) n) (start : Fin n → LadderState ℕ) (a : ℝ) (i : Fin m),
    0 < a ∧ OriginField B a ((η*c)⁻¹) ∧ 0 < response B i.succ i.succ ∧
    Tendsto (batchInfo B (fun _ => start) (count m a) depth i a ε) atTop atTop

theorem batch_iff (deep : Tendsto depth (𝓝[≠] 0) atTop) (hε : 0 < ε) :
    BatchEligible depth η c ε m n ↔ Eligible depth η c ε m n := by
  constructor
  · rintro ⟨hm,B,s,a,i,ha,e,p,g⟩
    exact ⟨hm,B,s,a,i,ha,e,p,(growth_iff B s hm deep i ha hε p).mpr
      ((integers_grow B s hm deep i ha hε p).mp g)⟩
  · rintro ⟨hm,B,s,a,i,ha,e,p,g⟩
    exact ⟨hm,B,s,a,i,ha,e,p,(integers_grow B s hm deep i ha hε p).mpr
      ((growth_iff B s hm deep i ha hε p).mp g)⟩

theorem batch_minimum (init : Fin 3 → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c) (hε : 0 < ε) :
    IsLeast {k | ∃ d, BatchEligible depth η c ε d k} 3 ∧
    ∀ d k, BatchEligible depth η c ε d k →
      (IsLeast {j | ∃ l, BatchEligible depth η c ε l j} k ↔ d = 3 ∧ k = 3) := by
  simp only [batch_iff deep hε]
  exact optimum 0 init deep he hc hε

/-! ### Repeated batches and clock spacing

The ledger charges the measured exchange at each observation once.
It assumes identical preparations and no recovery of earlier transfers.
The denominator is the cell energy at the last observation.
-/

def spent (X : ℕ → ℝ) (k : ℕ) := ∑ j ∈ Finset.range k, X (j+1)

theorem eventual_surplus {F E : ℕ → ℝ} {d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    (floorE : ∀ᶠ k in atTop, b ≤ E k)
    (lim : Tendsto (fun k => (F (k+1) - F k) / E (k+1)) atTop (𝓝 d)) :
    ∀ᶠ k in atTop, 0 < F k := by
  have step : ∀ᶠ k in atTop, d/2*b ≤ F (k+1) - F k := by
    filter_upwards [(show Tendsto (fun k : ℕ => k + 1) atTop atTop from (tendsto_add_atTop_iff_nat 1).mpr tendsto_id).eventually floorE,lim.eventually (Ioi_mem_nhds (half_lt_self hd))] with k h e
    exact (mul_le_mul_of_nonneg_left h (half_pos hd).le).trans
      ((lt_div_iff₀ (hb.trans_le h)).mp e).le
  obtain ⟨N,hN⟩ := eventually_atTop.1 step
  have bound (k : ℕ) (hk : N ≤ k) :
      (k : ℝ)*(d/2*b) + (F N - N*(d/2*b)) ≤ F k := by
    induction k, hk using Nat.le_induction with
    | base => linarith
    | succ k h ih =>
      push_cast
      linarith [hN k h]
  have up := tendsto_atTop_add_const_right atTop (F N - N*(d/2*b))
    (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (half_pos hd) hb))
  filter_upwards [eventually_ge_atTop N,up.eventually_gt_atTop 0] with k h e
  exact lt_of_lt_of_le e (bound k h)

theorem ledger_step {X E : ℕ → ℝ} {q g : ℝ}
    (charge : Tendsto (fun k => X (k+1) / E (k+1)) atTop (𝓝 q))
    (growth : Tendsto (fun k => (E (k+1) - E k) / E (k+1)) atTop (𝓝 g))
    (z : ℝ) :
    Tendsto (fun k => ((spent X (k+1) - z*E (k+1)) - (spent X k - z*E k)) / E (k+1))
      atTop (𝓝 (q - z*g)) := by
  apply (charge.sub (growth.const_mul z)).congr'
  filter_upwards with k
  rw [spent,spent,Finset.sum_range_succ]
  ring

theorem ledger_limit {X E : ℕ → ℝ} {q g b : ℝ}
    (hb : 0 < b) (floorE : ∀ᶠ k in atTop, b ≤ E k)
    (charge : Tendsto (fun k => X (k+1) / E (k+1)) atTop (𝓝 q))
    (growth : Tendsto (fun k => (E (k+1) - E k) / E (k+1)) atTop (𝓝 g))
    (hg : 0 < g) :
    Tendsto (fun k => spent X k / E k) atTop (𝓝 (q/g)) := by
  have pos : ∀ᶠ k in atTop, 0 < E k := by
    filter_upwards [floorE] with k h
    exact hb.trans_le h
  apply tendsto_order.2
  constructor
  · intro z hz
    have d := sub_pos.mpr ((lt_div_iff₀ hg).mp hz)
    have h := eventual_surplus (F := fun k => spent X k - z*E k)
      d hb floorE (ledger_step charge growth z)
    filter_upwards [pos,h] with k p e
    exact (lt_div_iff₀ p).mpr (sub_pos.mp e)
  · intro z hz
    have d : 0 < -(q - z*g) := neg_pos.mpr (sub_neg.mpr ((div_lt_iff₀ hg).mp hz))
    have h : ∀ᶠ k in atTop, 0 < -(spent X k - z*E k) := by
      apply eventual_surplus (F := fun k => -(spent X k - z*E k)) d hb floorE
      apply (ledger_step charge growth z).neg.congr'
      filter_upwards with k
      ring
    filter_upwards [pos,h] with k p e
    exact (div_lt_iff₀ p).mpr (sub_neg.mp (neg_pos.mp e))

theorem ledger_overrun {X E : ℕ → ℝ} {q b : ℝ}
    (hb : 0 < b) (floorE : ∀ᶠ k in atTop, b ≤ E k)
    (charge : Tendsto (fun k => X (k+1) / E (k+1)) atTop (𝓝 q))
    (growth : Tendsto (fun k => (E (k+1) - E k) / E (k+1)) atTop (𝓝 0))
    (hq : 0 < q) :
    Tendsto (fun k => spent X k / E k) atTop atTop := by
  refine tendsto_atTop.2 fun z => ?_
  have h := eventual_surplus (F := fun k => spent X k - z*E k)
    (show 0 < q - z*0 by simpa using hq) hb floorE (ledger_step charge growth z)
  have pos : ∀ᶠ k in atTop, 0 < E k := by
    filter_upwards [floorE] with k hE
    exact hb.trans_le hE
  filter_upwards [pos,h] with k p e
  exact (le_div_iff₀ p).mpr (sub_pos.mp e).le

def bill (depth : ℝ → ℕ) (i : Fin m) (c a ε : ℝ) (τ : ℕ → ℝ) (k : ℕ) :=
  spent (fun j => batchExchange (axes m r) initial depth i a ε (τ j)) k /
    cellEnergy m r c a (τ k)

variable {a δ : ℝ} {τ : ℕ → ℝ}

theorem fractional_gain (hm : 2 ≤ m) (hc : 0 < c)
    (gap : Tendsto (fun k => τ (k+1) - τ k) atTop (𝓝 δ)) :
    Tendsto (fun k => (cellEnergy m r c a (τ (k+1)) - cellEnergy m r c a (τ k)) /
      cellEnergy m r c a (τ (k+1))) atTop
      (𝓝 (1 - Real.exp (-(((m : ℝ)-2)*a)*δ))) := by
  apply (tendsto_const_nhds.sub (gap.const_mul (-(((m : ℝ)-2)*a))).rexp).congr'
  filter_upwards with k
  have hp := energy_pos r hm hc
  simp only [energy_formula]
  rw [show -(((m : ℝ)-2)*a)*(τ (k+1) - τ k) =
        ((m : ℝ)-2)*a*τ k - ((m : ℝ)-2)*a*τ (k+1) by ring,Real.exp_sub]
  field_simp

theorem energy_floor (hm : 2 ≤ m) (hc : 0 < c) (ha : 0 < a) (late : Tendsto τ atTop atTop) :
    ∀ᶠ k in atTop, energyFactor m r c ≤ cellEnergy m r c a (τ k) := by
  filter_upwards [late.eventually_ge_atTop 0] with k h
  have d : 0 ≤ (m : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hm)
  rw [energy_formula]
  exact le_mul_of_one_le_left (energy_pos r hm hc).le (Real.one_le_exp_iff.mpr (by positivity))

theorem repeated_limit (hm : 3 ≤ m) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (late : Tendsto τ atTop atTop)
    (gap : Tendsto (fun k => τ (k+1) - τ k) atTop (𝓝 δ)) (hd : 0 < δ) :
    Tendsto (bill r initial depth i c a ε τ) atTop
      (𝓝 ((2*c*ε^2/(m : ℝ)) / (1 - Real.exp (-(((m : ℝ)-2)*a)*δ)))) := by
  have two : 2 ≤ m := by omega
  have d : 0 < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have pos : 0 < 1 - Real.exp (-(((m : ℝ)-2)*a)*δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hd))
  have charge := (exchange_limit r initial two deep i hc ha hε).comp
    ((tendsto_add_atTop_iff_nat 1).mpr late)
  exact ledger_limit (X := fun k => batchExchange (axes m r) initial depth i a ε (τ k))
    (E := fun k => cellEnergy m r c a (τ k)) (energy_pos r two hc)
    (energy_floor r two hc ha late) charge (fractional_gain r two hc gap) pos

theorem shrinking_overrun (hm : 2 ≤ m) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (late : Tendsto τ atTop atTop)
    (gap : Tendsto (fun k => τ (k+1) - τ k) atTop (𝓝 0)) :
    Tendsto (bill r initial depth i c a ε τ) atTop atTop := by
  have charge := (exchange_limit r initial hm deep i hc ha hε).comp
    ((tendsto_add_atTop_iff_nat 1).mpr late)
  have growth := fractional_gain r (a := a) hm hc gap
  rw [mul_zero,Real.exp_zero,sub_self] at growth
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact ledger_overrun (X := fun k => batchExchange (axes m r) initial depth i a ε (τ k))
    (E := fun k => cellEnergy m r c a (τ k)) (energy_pos r hm hc)
    (energy_floor r hm hc ha late) charge growth (by positivity)

/-- The clock rate is the scale factor along a comoving worldline. -/
def elapsed (a t : ℝ) := (Real.exp (a*t) - 1) / a

def ticks (a : ℝ) (k : ℕ) := Real.log ((k : ℝ) + 1) / a

theorem clock_rate (ha : 0 < a) (t : ℝ) :
    HasDerivAt (elapsed a) (Real.exp (a*t)) t := by
  unfold elapsed
  convert ((((hasDerivAt_id' t).const_mul a).exp.sub_const 1).div_const a) using 1
  field_simp

theorem equal_ticks (ha : 0 < a) (k : ℕ) :
    elapsed a (ticks a (k+1)) - elapsed a (ticks a k) = 1/a := by
  simp only [elapsed,ticks,mul_div_cancel₀ _ ha.ne',Real.exp_log (by positivity :
    0 < ((k+1 : ℕ) : ℝ) + 1),Real.exp_log (by positivity : 0 < (k : ℝ) + 1)]
  push_cast
  ring

theorem clock_overrun (hm : 2 ≤ m) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (bill r initial depth i c a ε (ticks a)) atTop atTop := by
  apply shrinking_overrun r initial hm deep i hc ha hε
  · exact (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).atTop_div_const ha
  · have h := ((tendsto_add_atTop_iff_nat 1).mpr Real.tendsto_log_nat_add_one_sub_log).div_const a
    simpa [ticks,sub_div] using h

/-- For regularly spaced chart samples, strict inequalities locate
the eventual budget regime. Equality only fixes the limiting ratio. -/
theorem chart_budget (hm : 3 ≤ m) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (i : Fin m) (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε) (hd : 0 < δ) :
    let q := 2*c*ε^2/(m : ℝ)
    let g := 1 - Real.exp (-(((m : ℝ)-2)*a)*δ)
    let F := bill r initial depth i c a ε (fun k => (k : ℝ)*δ)
    (q < g → ∀ᶠ k in atTop, F k < 1) ∧
    (g < q → ∀ᶠ k in atTop, 1 < F k) ∧
    (q = g → Tendsto F atTop (𝓝 1)) := by
  intro q g F
  have d : 0 < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have pos : 0 < g := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hd))
  have gap : Tendsto (fun k : ℕ => ((k+1 : ℕ) : ℝ)*δ - (k : ℝ)*δ) atTop (𝓝 δ) := by
    simp [add_mul]
  have lim : Tendsto F atTop (𝓝 (q/g)) :=
    repeated_limit r initial hm deep i hc ha hε (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
      gap hd
  refine ⟨fun h => lim.eventually (Iio_mem_nhds ((div_lt_one pos).mpr h)),
    fun h => lim.eventually (Ioi_mem_nhds ((one_lt_div pos).mpr h)),fun h => ?_⟩
  rwa [h,div_self pos.ne'] at lim

theorem two_overrun (init : Fin 2 → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (i : Fin 2) (hc : 0 < c) (ha : 0 < a)
    (hε : 0 < ε) (late : Tendsto τ atTop atTop) :
    Tendsto (bill r init depth i c a ε τ) atTop atTop := by
  have charge := (exchange_limit r init le_rfl deep i hc ha hε).comp
    ((tendsto_add_atTop_iff_nat 1).mpr late)
  apply ledger_overrun (X := fun k => batchExchange (axes 2 r) init depth i a ε (τ k))
    (E := fun k => cellEnergy 2 r c a (τ k)) (energy_pos r le_rfl hc)
    (energy_floor r le_rfl hc ha late) charge _ (by positivity)
  simp [energy_formula]

/-! ### Recovery and reuse of a finite record on the three-axis clock

We compare a net charge with the energy increment at each tick. The
recovery fraction is an input to the ledger. One finite record is cleared
per tick with its later label retained, in the abstract second-law model.
-/

namespace Reuse

open Landauer RecordRecovery

variable (init : Fin 3 → LadderState ℕ) (i : Fin 3)

def energy (r : ℕ) (c a : ℝ) (k : ℕ) := cellEnergy 3 r c a (ticks a k)

def transfer (depth : ℝ → ℕ) (a ε : ℝ) (k : ℕ) :=
  batchExchange (axes 3 r) init depth i a ε (ticks a k)

def rate (r : ℕ) (c ε : ℝ) := 2*c*ε^2/3 * energyFactor 3 r c

theorem tick_energy (ha : 0 < a) (c : ℝ) (k : ℕ) :
    energy r c a k = ((k : ℝ)+1) * energyFactor 3 r c := by
  rw [energy,energy_formula,ticks]
  norm_num
  rw [mul_div_cancel₀ _ ha.ne',Real.exp_log (by positivity)]
  exact Or.inl rfl

theorem increment (ha : 0 < a) (c : ℝ) (k : ℕ) :
    energy r c a (k+1) - energy r c a k = energyFactor 3 r c := by
  rw [tick_energy r ha,tick_energy r ha]
  push_cast
  ring

theorem rate_pos (hc : 0 < c) (hε : 0 < ε) : 0 < rate r c ε :=
  mul_pos (by positivity) (energy_pos r (by decide) hc)

theorem transfer_limit (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (fun k : ℕ => transfer r init i depth a ε k / ((k : ℝ)+1))
      atTop (𝓝 (rate r c ε)) := by
  have late : Tendsto (ticks a) atTop atTop := (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).atTop_div_const ha
  have h := ((exchange_limit r init (by decide) deep i hc ha hε).comp late).mul_const
    (energyFactor 3 r c)
  norm_num at h
  have p := energy_pos r (show 2 ≤ 3 by decide) hc
  apply h.congr'
  filter_upwards with k
  change transfer r init i depth a ε k / energy r c a k * energyFactor 3 r c = _
  rw [tick_energy r ha]
  field_simp

theorem transfer_grows (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (transfer r init i depth a ε) atTop atTop := by
  have up := tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  apply (up.atTop_mul_pos (rate_pos r one_pos hε)
    (transfer_limit r init i deep one_pos ha hε)).congr'
  filter_upwards with k
  exact mul_div_cancel₀ _ (by positivity)

variable {X A Y : Type} [Fintype X] [Fintype A] [Fintype Y]
  [DecidableEq A] [DecidableEq Y]
  (bath : ThermalBath) (p : ProbDist X) (first : X → A) (later : X → Y) (blank : A)

def price := bath.kT * (shannonEntropy (pushDist (fun x => (first x,later x)) p) -
  shannonEntropy (pushDist later p))

theorem price_nonneg : 0 ≤ price bath p first later := by
  have proj := shannonEntropy_push_le Prod.snd
    (pushDist (fun x => (first x,later x)) p)
  rw [pushDist_pushDist] at proj
  exact mul_nonneg bath.kT_pos.le (sub_nonneg.mpr proj)

def FitsTick (depth : ℝ → ℕ) (c a ε : ℝ) (recover : ℕ → ℝ) (k : ℕ) :=
  let net := (1 - recover (k+1)) * transfer r init i depth a ε (k+1)
  ClearGiven bath p first later blank (energy r c a (k+1) - energy r c a k - net)

theorem tick_iff (depth : ℝ → ℕ) (c : ℝ) (ha : 0 < a) (ε : ℝ)
    (recover : ℕ → ℝ) (k : ℕ) :
    FitsTick r init i bath p first later blank depth c a ε recover k ↔
      (1 - recover (k+1)) * transfer r init i depth a ε (k+1) + price bath p first later ≤
        energyFactor 3 r c := by
  simp only [FitsTick,clear_given_iff,increment r ha,price]
  constructor <;> intro e <;> linarith

theorem full_tick (depth : ℝ → ℕ) (c : ℝ) (ha : 0 < a) (ε : ℝ)
    (recover : ℕ → ℝ) (k : ℕ)
    (full : (1 - recover (k+1)) * transfer r init i depth a ε (k+1) = energyFactor 3 r c) :
    FitsTick r init i bath p first later blank depth c a ε recover k ↔ Predicts p first later := by
  simp only [FitsTick,increment r ha,full,sub_self]
  exact predict_iff p first later bath blank

variable {recover : ℕ → ℝ} {limitShare : ℝ}

theorem residual_limit (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (fraction : Tendsto (fun k : ℕ => ((k : ℝ)+1) * (1 - recover k)) atTop (𝓝 limitShare)) :
    Tendsto (fun k => (1 - recover k) * transfer r init i depth a ε k + price bath p first later)
      atTop (𝓝 (limitShare * rate r c ε + price bath p first later)) := by
  apply ((fraction.mul (transfer_limit r init i deep hc ha hε)).add_const _).congr'
  filter_upwards with k
  field_simp

theorem boundary (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (fraction : Tendsto (fun k : ℕ => ((k : ℝ)+1) * (1 - recover k)) atTop (𝓝 limitShare)) :
    let total := limitShare * rate r c ε + price bath p first later
    let fit := FitsTick r init i bath p first later blank depth c a ε recover
    (total < energyFactor 3 r c → ∀ᶠ k in atTop, fit k) ∧
    (energyFactor 3 r c < total → ∀ᶠ k in atTop, ¬ fit k) := by
  have lim := (tendsto_add_atTop_iff_nat 1).mpr
    (residual_limit r init i bath p first later deep hc ha hε fraction)
  constructor
  · intro h
    filter_upwards [lim.eventually (Iio_mem_nhds h)] with k e
    exact (tick_iff r init i bath p first later blank depth c ha ε recover k).mpr e.le
  · intro h
    filter_upwards [lim.eventually (Ioi_mem_nhds h)] with k e
    exact mt (tick_iff r init i bath p first later blank depth c ha ε recover k).mp
      (not_le_of_gt e)

/-- If every late tick must pay its own way, any recovery
fraction capped at one must approach one. This does not assume a rate of convergence. -/
theorem necessary (deep : Tendsto depth (𝓝[≠] 0) atTop)
    {c : ℝ} (ha : 0 < a) (hε : 0 < ε) (cap : ∀ k, recover k ≤ 1)
    (fits : ∀ᶠ k in atTop, FitsTick r init i bath p first later blank depth c a ε recover k) :
    Tendsto recover atTop (𝓝 1) ∧ price bath p first later ≤ energyFactor 3 r c := by
  have up := (tendsto_add_atTop_iff_nat 1).mpr (transfer_grows r init i deep ha hε)
  have bound : ∀ᶠ k in atTop, 1 - recover (k+1) ≤
      (energyFactor 3 r c - price bath p first later) / transfer r init i depth a ε (k+1) := by
    filter_upwards [fits,up.eventually_gt_atTop 0] with k h e
    exact (le_div_iff₀ e).mpr (le_sub_iff_add_le.mpr
      ((tick_iff r init i bath p first later blank depth c ha ε recover k).mp h))
  constructor
  · have top := (tendsto_const_nhds (x := energyFactor 3 r c - price bath p first later)).div_atTop up
    have z := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
      (Eventually.of_forall fun k => sub_nonneg.mpr (cap (k+1))) bound
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa using z.const_sub 1
  · obtain ⟨k,h,e⟩ := (fits.and (up.eventually_gt_atTop 0)).exists
    have paid := (tick_iff r init i bath p first later blank depth c ha ε recover k).mp h
    exact le_trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (cap _)) e.le)) paid

def netBill (depth : ℝ → ℕ) (c a ε : ℝ) (recover : ℕ → ℝ) (k : ℕ) :=
  spent (fun j => (1 - recover j) * transfer r init i depth a ε j +
    price bath p first later) k / energy r c a k

theorem cumulative (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (fraction : Tendsto (fun k : ℕ => ((k : ℝ)+1) * (1 - recover k)) atTop (𝓝 limitShare)) :
    Tendsto (netBill r init i bath p first later depth c a ε recover) atTop
      (𝓝 ((limitShare * rate r c ε + price bath p first later) / energyFactor 3 r c)) := by
  have lim := (tendsto_add_atTop_iff_nat 1).mpr
    (residual_limit r init i bath p first later deep hc ha hε fraction)
  have h := (lim.cesaro.mul (tendsto_natCast_div_add_atTop (1 : ℝ))).div_const
    (energyFactor 3 r c)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  rw [netBill,spent,tick_energy r ha]
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp

theorem price_zero :
    price bath p first later = 0 ↔ Predicts p first later := by
  rw [← entropy_iff,← sub_nonpos,← mul_le_mul_iff_right₀ bath.kT_pos,mul_zero]
  exact ⟨fun h => h.le,fun h => le_antisymm h (price_nonneg bath p first later)⟩

/-- At the limiting recovery boundary even a positive constant
conditional reset cost forces the cumulative ratio above one. -/
theorem retention (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (fraction : Tendsto (fun k : ℕ => ((k : ℝ)+1) * (1 - recover k)) atTop (𝓝 limitShare))
    (tight : limitShare * rate r c ε = energyFactor 3 r c) :
    let F := netBill r init i bath p first later depth c a ε recover
    (Tendsto F atTop (𝓝 1) ↔ Predicts p first later) ∧
    (¬ Predicts p first later → ∀ᶠ k in atTop, 1 < F k) := by
  have lim := cumulative r init i bath p first later deep hc ha hε fraction
  rw [tight] at lim
  have pos := energy_pos r (show 2 ≤ 3 by decide) hc
  constructor
  · rw [← price_zero]
    constructor
    · intro h
      have e := (div_eq_iff pos.ne').mp (tendsto_nhds_unique lim h)
      linarith
    · intro h
      rwa [h,add_zero,div_self pos.ne'] at lim
  · intro lost
    have d := lt_of_le_of_ne (price_nonneg bath p first later)
      (Ne.symm (mt (price_zero bath p first later).mp lost))
    exact lim.eventually (Ioi_mem_nhds ((one_lt_div pos).mpr (by linarith)))


/-- A formal recovery schedule, with no apparatus assumed to realize it.
The available margin after paying for the reset caps the net transfer. -/
def schedule (depth : ℝ → ℕ) (c a ε : ℝ) (k : ℕ) :=
  max 0 (1 - (energyFactor 3 r c - price bath p first later) /
    transfer r init i depth a ε k)

theorem attainable (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (ha : 0 < a) (hε : 0 < ε) (c : ℝ) :
    (∃ f : ℕ → ℝ, (∀ k, f k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ᶠ k in atTop, FitsTick r init i bath p first later blank depth c a ε f k) ↔
      price bath p first later ≤ energyFactor 3 r c := by
  constructor
  · rintro ⟨f,h,e⟩
    exact (necessary r init i bath p first later blank deep ha hε (fun k => (h k).2) e).2
  · intro priceBound
    let f := schedule r init i bath p first later depth c a ε
    refine ⟨fun k => min 1 (f k),fun k => ⟨le_min zero_le_one (le_max_left _ _),
      min_le_left _ _⟩,?_⟩
    have up := (tendsto_add_atTop_iff_nat 1).mpr (transfer_grows r init i deep ha hε)
    filter_upwards [up.eventually_gt_atTop 0] with k hk
    rw [tick_iff r init i bath p first later blank depth c ha ε]
    apply le_sub_iff_add_le.mp
    apply (le_div_iff₀ hk).mp
    rw [sub_le_comm]
    exact le_min (sub_le_self _ (div_nonneg (sub_nonneg.mpr priceBound) hk.le))
      (le_max_right _ _)

end Reuse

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
#print axioms cell_identity
#print axioms drive_limit
#print axioms cell_limit
#print axioms growth_iff
#print axioms energy_formula
#print axioms energy_pos
#print axioms info_energy
#print axioms feasible_bounds
#print axioms axes_feasible
#print axioms optimum
#print axioms fixed_population
#print axioms growth_pressure
#print axioms allocated
#print axioms pool_cycle
#print axioms fill
#print axioms batch_factor
#print axioms integers_grow
#print axioms supply_iff
#print axioms per_array
#print axioms fixed_cost
#print axioms exchange_limit
#print axioms exchange_below
#print axioms batch_iff
#print axioms batch_minimum
#print axioms eventual_surplus
#print axioms ledger_step
#print axioms ledger_limit
#print axioms ledger_overrun
#print axioms fractional_gain
#print axioms energy_floor
#print axioms repeated_limit
#print axioms shrinking_overrun
#print axioms clock_rate
#print axioms equal_ticks
#print axioms clock_overrun
#print axioms chart_budget
#print axioms two_overrun
#print axioms Reuse.tick_energy
#print axioms Reuse.increment
#print axioms Reuse.rate_pos
#print axioms Reuse.transfer_limit
#print axioms Reuse.transfer_grows
#print axioms Reuse.price_nonneg
#print axioms Reuse.tick_iff
#print axioms Reuse.full_tick
#print axioms Reuse.residual_limit
#print axioms Reuse.boundary
#print axioms Reuse.necessary
#print axioms Reuse.cumulative
#print axioms Reuse.price_zero
#print axioms Reuse.retention
#print axioms Reuse.attainable
end
end Unification.RegistrationCore.ThermalDigits.ContactDimension
