import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-!
# One pulse at the entrance to a nonlinear shell cascade

A forced quadratic shell family has a common finite-energy steady profile
and unit energy flux across every cut. At that profile the scalar response
moments have arbitrarily large Hankel rank when both nearest-neighbour
derivatives are nonzero. Changing a coefficient can leave the steady record
intact while collapsing the response to rank one.

The proofs use componentwise derivatives and finite powers of a row-finite
linear map. No infinite evolution operator or convergent time series is assumed.
-/
namespace Unification.CascadeResponse
noncomputable section

abbrev Profile := ℕ → ℝ

/-- The input at shell zero is fixed at one. -/
def input (β : ℝ) (x : Profile) : ℕ → ℝ
  | 0 => 1
  | j+1 => (1-β) * x j ^ 2 + β * x j * x (j+1)

def output (β : ℝ) (x : Profile) (j : ℕ) :=
  (1-β) * x j * x (j+1) + β * x (j+1) ^ 2

def field (b β : ℝ) (x : Profile) (j : ℕ) :=
  b^j * (input β x j - output β x j)

def flux (β : ℝ) (x : Profile) (j : ℕ) := x j * output β x j

def energy (b : ℝ) (x : Profile) (j : ℕ) := x j ^ 2 / (2 * b^j)

def steady : Profile := fun _ => 1

theorem balanced (b β : ℝ) : field b β steady = 0 ∧ ∀ j, flux β steady j = 1 := by
  constructor
  · funext j
    cases j <;> simp [field,input,output,steady]
  · intro j
    simp [flux,output,steady]

theorem finite_energy {b : ℝ} (hb : 1 < b) :
    HasSum (energy b steady) (1/2 * (1 - b⁻¹)⁻¹) := by
  have hp : 0 < b := by linarith
  have h := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hp.le)
    (inv_lt_one_of_one_lt₀ hb)).mul_left (1/2 : ℝ)
  unfold energy
  simpa [steady,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h

/-- Energy rate in shells 0 through n, for an arbitrary instantaneous profile. -/
theorem budget {b : ℝ} (hb : 0 < b) (β : ℝ) (x : Profile) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), x j * field b β x j / b^j) = x 0 - flux β x n := by
  induction n with
  | zero => simp [field,input,flux]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    unfold field flux
    rw [← mul_assoc, mul_right_comm (x (n+1)), mul_div_cancel_right₀ _ (pow_ne_zero _ hb.ne')]
    simp only [input,output]
    ring

theorem energy_rate {b : ℝ} (β : ℝ) {x : ℝ → Profile} {t : ℝ}
    (h : ∀ j, HasDerivAt (fun s => x s j) (field b β (x t) j) t) (j : ℕ) :
    HasDerivAt (fun s => energy b (x s) j) (x t j * field b β (x t) j / b^j) t := by
  convert ((h j).pow 2).div_const (2*b^j) using 1
  · rfl
  simp
  ring

/-- A tridiagonal linear response. Edge j joins j to j+1. -/
structure Chain where
  down : ℕ → ℝ
  diag : ℕ → ℝ
  up : ℕ → ℝ

def Chain.row (A : Chain) (v : Profile) : ℕ → ℝ
  | 0 => A.diag 0 * v 0 + A.up 0 * v 1
  | j+1 => A.down j * v j + A.diag (j+1) * v (j+1) + A.up (j+1) * v (j+2)

def Chain.op (A : Chain) : Module.End ℝ Profile where
  toFun := A.row
  map_add' := by
    intro x y
    funext j
    cases j <;> simp [Chain.row] <;> ring
  map_smul' := by
    intro c x
    funext j
    cases j <;> simp [Chain.row] <;> ring

theorem row_apply (A : Chain) (x : Profile) (j : ℕ) : A.op x j = A.row x j := rfl

def tangent (b β : ℝ) : Chain where
  down j := b^(j+1) * (2-β)
  diag j := if j = 0 then β-1 else b^j * (2*β-1)
  up j := -(b^j * (1+β))

/-- Differentiate the quadratic dynamics along any curve through the steady profile. -/
theorem along_curve (b β : ℝ) (x : ℝ → Profile) (v : Profile)
    (hx : x 0 = steady) (h : ∀ i, HasDerivAt (fun r => x r i) (v i) 0) (j : ℕ) :
    HasDerivAt (fun r => field b β (x r) j) ((tangent b β).op v j) 0 := by
  have ho (k : ℕ) := (((h k).const_mul (1-β)).mul (h (k+1))).add
    (((h (k+1)).pow 2).const_mul β)
  rw [row_apply]
  cases j with
  | zero =>
    convert (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (ho 0)).const_mul (b^0)) using 1
    · rfl
    simp [Chain.row,tangent,hx,steady]
    ring
  | succ j =>
    have hi := (((h j).pow 2).const_mul (1-β)).add (((h j).const_mul β).mul (h (j+1)))
    convert ((hi.sub (ho (j+1))).const_mul (b^(j+1))) using 1
    · rfl
    simp [Chain.row,tangent,hx,steady]
    ring

theorem linearization (b β : ℝ) (v : Profile) (j : ℕ) :
    HasDerivAt (fun r : ℝ => field b β (fun i => 1 + r * v i) j)
      ((tangent b β).op v j) 0 := by
  apply along_curve b β (fun r i => 1 + r * v i) v _ _ j
  · ext; simp [steady]
  · intro i
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add 1)


def pulse : Profile := fun j => if j = 0 then 1 else 0

def moment (A : Chain) (k : ℕ) := (A.op ^ k) pulse 0

/-- The impulse cannot reach shell j in fewer than j applications. -/
theorem front (A : Chain) (k j : ℕ) (h : k < j) : (A.op^k) pulse j = 0 := by
  induction k generalizing j with
  | zero => simp [pulse, h.ne']
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ',mul_apply_eq_comp,row_apply,Chain.row,
        ih j (by omega),ih (j+1) (by omega),ih (j+2) (by omega)]
      ring

theorem arrival (A : Chain) (k : ℕ) :
    (A.op^k) pulse k = ∏ j ∈ Finset.range k, A.down j := by
  induction k with
  | zero => simp [pulse]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,row_apply,Chain.row,
      front A k (k+1) (by omega),front A k (k+2) (by omega),ih,Finset.prod_range_succ]
    ring

/-- The first n+1 readings at shell zero distinguish the first n+1 coordinates
of any two inputs by linearity, provided no intervening upward link vanishes. -/
theorem observe (A : Chain) (n : ℕ) (v : Profile)
    (hu : ∀ j < n, A.up j ≠ 0)
    (hz : ∀ i ≤ n, (A.op^i) v 0 = 0) : v n = 0 := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    cases n with
    | zero => simpa using hz 0 le_rfl
    | succ k =>
      have hk := ih k (by omega) v (fun j hj => hu j (by omega))
        (fun i hi => hz i (by omega))
      have ha := ih k (by omega) (A.op v) (fun j hj => hu j (by omega)) (by
        intro i hi
        simpa only [pow_succ,mul_apply_eq_comp] using hz (i+1) (by omega))
      rw [row_apply] at ha
      apply (mul_eq_zero.mp (show A.up k * v (k+1) = 0 from ?_)).resolve_left (hu k (by omega))
      cases k with
      | zero => simpa [Chain.row,hk] using ha
      | succ l =>
        have hl := ih l (by omega) v (fun j hj => hu j (by omega))
          (fun i hi => hz i (by omega))
        simpa [Chain.row,hk,hl] using ha

/-- A finite relation among the columns of the scalar Hankel block is trivial. -/
theorem hankel_kernel (A : Chain) (n : ℕ)
    (hd : ∀ j, j+1 < n → A.down j ≠ 0) (hu : ∀ j, j+1 < n → A.up j ≠ 0)
    (c : Fin n → ℝ) (h : ∀ i : Fin n, ∑ j : Fin n, c j * moment A (i.val + j.val) = 0) :
    ∀ j, c j = 0 := by
  classical
  let v := ∑ j : Fin n, c j • ((A.op ^ j.val) pulse)
  have hz : ∀ i < n, (A.op^i) v 0 = 0 := by
    intro i hi
    simpa only [v,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      moment,pow_add,mul_apply_eq_comp] using h ⟨i,hi⟩
  intro j
  by_contra hj
  let s := Finset.univ.filter (fun i : Fin n => c i ≠ 0)
  have hs : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let k := s.max' hs
  have hk : c k ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have observed := observe A k.val v (fun i hi => hu i (by omega))
    (fun i hi => hz i (by omega))
  simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at observed
  rw [Finset.sum_eq_single k,arrival] at observed
  · exact (mul_ne_zero hk (Finset.prod_ne_zero_iff.mpr (fun i hi =>
      hd i (by have := Finset.mem_range.mp hi; omega)))) observed
  · intro i _ hne
    by_cases hci : c i = 0
    · simp [hci]
    have le : i ≤ k := s.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hci⟩)
    rw [front A i.val k.val (Fin.lt_def.mp (lt_of_le_of_ne le hne)),mul_zero]
  · simp


variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Any factorization of the first 2n−1 moments through linear state
coordinates uses at least n dimensions. The two families need not be powers. -/
theorem size_bound [FiniteDimensional ℝ E] (A : Chain) (n : ℕ)
    (hd : ∀ j, j+1 < n → A.down j ≠ 0) (hu : ∀ j, j+1 < n → A.up j ≠ 0)
    (read : Fin n → E →ₗ[ℝ] ℝ) (reach : Fin n → E)
    (same : ∀ i j : Fin n, read i (reach j) = moment A (i.val+j.val)) :
    n ≤ Module.finrank ℝ E := by
  have li : LinearIndependent ℝ reach := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply hankel_kernel A n hd hu c
    intro i
    simpa only [map_sum,map_smul,smul_eq_mul,same,map_zero] using congrArg (read i) hc
  simpa using li.fintype_card_le_finrank

/-- A constant-coefficient state model matching the moments at all orders
cannot be finite-dimensional when both directions are coupled. -/
theorem infinite_response {b β : ℝ} (hb : 1 < b) (hβ : β ≠ -1) (hβ' : β ≠ 2)
    (B : Module.End ℝ E) (v : E) (c : E →ₗ[ℝ] ℝ)
    (same : ∀ k, c ((B^k) v) = moment (tangent b β) k) :
    ¬ FiniteDimensional ℝ E := by
  intro h
  let _ : FiniteDimensional ℝ E := h
  have hp : 0 < b := by linarith
  have hd : ∀ j, (tangent b β).down j ≠ 0 := by
    intro j
    exact mul_ne_zero (pow_ne_zero _ hp.ne') (sub_ne_zero.mpr hβ'.symm)
  have hu : ∀ j, (tangent b β).up j ≠ 0 := by
    intro j
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp.ne') (by intro hz; apply hβ; linarith))
  have bound := size_bound (tangent b β) (Module.finrank ℝ E + 1)
    (fun j _ => hd j) (fun j _ => hu j)
    (fun i => c.comp (B ^ i.val)) (fun j => (B ^ j.val) v)
    (by intro i j; rw [← same,pow_add,mul_apply_eq_comp]; rfl)
  omega

/-- With β = −1 the link back to the observed shell vanishes to first order.
Steady flux remains one. -/
theorem one_way (b : ℝ) (k : ℕ) : moment (tangent b (-1)) k = (-2)^k := by
  induction k with
  | zero => simp [moment,pulse]
  | succ k ih =>
    unfold moment at *
    rw [pow_succ',mul_apply_eq_comp,row_apply,Chain.row,ih,pow_succ]
    simp [tangent]
    ring


/-- The generator moments are actual time derivatives whenever a componentwise
solution of the linearized equations through the pulse is given. -/
theorem time_derivatives (A : Chain) (x : ℝ → Profile) (hx : x 0 = pulse)
    (ode : ∀ t j, HasDerivAt (fun s => x s j) (A.op (x t) j) t) (k : ℕ) :
    iteratedDeriv k (fun s => x s 0) 0 = moment A k := by
  have recur : ∀ n t j, HasDerivAt (fun s => (A.op^n) (x s) j)
      ((A.op^(n+1)) (x t) j) t := by
    intro n
    induction n with
    | zero => simpa using ode
    | succ n ih =>
      intro t j
      rw [pow_succ' A.op (n+1),mul_apply_eq_comp]
      simp only [pow_succ' A.op n,mul_apply_eq_comp,row_apply] at ih ⊢
      cases j with
      | zero => exact ((ih t 0).const_mul (A.diag 0)).add ((ih t 1).const_mul (A.up 0))
      | succ j => exact (((ih t j).const_mul (A.down j)).add
          ((ih t (j+1)).const_mul (A.diag (j+1)))).add ((ih t (j+2)).const_mul (A.up (j+1)))
  have eq : iteratedDeriv k (fun s => x s 0) = fun s => (A.op^k) (x s) 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun t => (recur k t 0).deriv
  simp only [eq,hx,moment]

/-- A separate nonlinear discrete experiment. The time step is part of the
model. This update need not be stable or conserve the continuous energy. -/
def advance (b β τ : ℝ) (x : Profile) : Profile := fun j => x j + τ * field b β x j

def sampled (b β τ : ℝ) : Chain where
  down j := τ * (tangent b β).down j
  diag j := 1 + τ * (tangent b β).diag j
  up j := τ * (tangent b β).up j

theorem sampled_apply (b β τ : ℝ) (v : Profile) (j : ℕ) :
    (sampled b β τ).op v j = v j + τ * (tangent b β).op v j := by
  cases j <;> simp only [row_apply,Chain.row,sampled] <;> ring

def run (b β τ : ℝ) (k : ℕ) (r : ℝ) : Profile :=
  (advance b β τ)^[k] (fun i => 1 + r * pulse i)

theorem run_base (b β τ : ℝ) (k : ℕ) : run b β τ k 0 = steady := by
  induction k with
  | zero => ext; simp [run,steady]
  | succ k ih =>
    unfold run at *
    rw [Function.iterate_succ_apply',ih]
    ext j
    simp [advance,(balanced b β).1]

theorem pulse_derivative (b β τ : ℝ) (k j : ℕ) :
    HasDerivAt (fun r => run b β τ k r j) (((sampled b β τ).op^k) pulse j) 0 := by
  induction k generalizing j with
  | zero =>
    simpa [run] using (((hasDerivAt_id' (0:ℝ)).mul_const (pulse j)).const_add 1)
  | succ k ih =>
    have d := along_curve b β (run b β τ k) _ (run_base b β τ k) ih j
    rw [pow_succ',mul_apply_eq_comp,sampled_apply]
    simpa only [run,Function.iterate_succ_apply',advance,Pi.add_def] using
      (ih j).add (d.const_mul τ)

/-- The measured sequence consists of derivatives in the kick size, all at
the same observed shell. -/
def response (b β τ : ℝ) (k : ℕ) := deriv (fun r => run b β τ k r 0) 0

theorem response_eq (b β τ : ℝ) (k : ℕ) :
    response b β τ k = moment (sampled b β τ) k := (pulse_derivative b β τ k 0).deriv

theorem control_response (b τ : ℝ) (k : ℕ) :
    response b (-1) τ k = (1-2*τ)^k := by
  rw [response_eq]
  induction k with
  | zero => simp [moment,pulse]
  | succ k ih =>
    unfold moment at *
    rw [pow_succ',mul_apply_eq_comp,row_apply,Chain.row,ih,pow_succ]
    simp [sampled,tangent]
    ring


section Models
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The hidden update and observation can be nonlinear. Their derivatives
at the unperturbed fixed point produce the linear factors. -/
theorem model_derivative (f : X → X) (g : X → ℝ) (kick : ℝ → X)
    (B : X →L[ℝ] X) (c : X →L[ℝ] ℝ) (v : X)
    (base : f (kick 0) = kick 0) (df : HasFDerivAt f B (kick 0))
    (dg : HasFDerivAt g c (kick 0)) (dk : HasDerivAt kick v 0) (k : ℕ) :
    deriv (fun r => g (f^[k] (kick r))) 0 =
      c ((B.toLinearMap ^ k) v) := by
  have fix (n : ℕ) : f^[n] (kick 0) = kick 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,base]
  have hv : HasDerivAt (fun r => f^[k] (kick r)) ((B.toLinearMap^k) v) 0 := by
    induction k with
    | zero => simpa using dk
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp]
      simp only [Function.iterate_succ_apply']
      exact df.comp_hasDerivAt_of_eq 0 ih (fix k).symm
  exact (dg.comp_hasDerivAt_of_eq 0 hv (fix k).symm).deriv

/-- For n ≥ 1, matching just lags 0 through 2n−2 of the pulse slope
requires at least n real state coordinates. The unperturbed state must
be a fixed point and all lags must share the same update and readout. -/
theorem nonlinear_bound [FiniteDimensional ℝ X] (n : ℕ)
    {b β τ : ℝ} (hb : 1 < b) (hβ : β ≠ -1) (hβ' : β ≠ 2) (ht : τ ≠ 0)
    (f : X → X) (g : X → ℝ) (kick : ℝ → X)
    (base : f (kick 0) = kick 0) (df : DifferentiableAt ℝ f (kick 0))
    (dg : DifferentiableAt ℝ g (kick 0)) (dk : DifferentiableAt ℝ kick 0)
    (agree : ∀ k : ℕ, k+1 < 2*n →
      deriv (fun r => g (f^[k] (kick r))) 0 = response b β τ k) :
    n ≤ Module.finrank ℝ X := by
  let B := (fderiv ℝ f (kick 0)).toLinearMap
  let c := (fderiv ℝ g (kick 0)).toLinearMap
  have hp : 0 < b := by linarith
  apply size_bound (sampled b β τ) n _ _ (fun i => c.comp (B ^ i.val))
    (fun j => (B ^ j.val) (deriv kick 0))
  · intro i j
    have he := agree (i.val + j.val) (by omega)
    rw [model_derivative f g kick _ _ _ base df.hasFDerivAt dg.hasFDerivAt
      dk.hasDerivAt,response_eq,pow_add,mul_apply_eq_comp] at he
    exact he
  · intro j _
    exact mul_ne_zero ht (mul_ne_zero (pow_ne_zero _ hp.ne') (sub_ne_zero.mpr hβ'.symm))
  · intro j _
    exact mul_ne_zero ht (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp.ne')
      (by intro hz; apply hβ; linarith)))

theorem no_finite_model {b β τ : ℝ} (hb : 1 < b) (hβ : β ≠ -1) (hβ' : β ≠ 2)
    (ht : τ ≠ 0) (f : X → X) (g : X → ℝ) (kick : ℝ → X)
    (base : f (kick 0) = kick 0) (df : DifferentiableAt ℝ f (kick 0))
    (dg : DifferentiableAt ℝ g (kick 0)) (dk : DifferentiableAt ℝ kick 0)
    (agree : ∀ k : ℕ, deriv (fun r => g (f^[k] (kick r))) 0 = response b β τ k) :
    ¬ FiniteDimensional ℝ X := by
  intro h
  let _ : FiniteDimensional ℝ X := h
  exact (Nat.lt_succ_self _).not_ge
    (nonlinear_bound (Module.finrank ℝ X + 1) hb hβ hβ' ht f g kick base df dg dk
      (fun k _ => agree k))

end Models

/-- Retain the first n shells of the tangent system, setting all omitted
perturbations to zero after every step. -/
def finitePulse (A : Chain) (n : ℕ) : ℕ → Profile
  | 0 => pulse
  | k+1 => fun j => if j < n then A.row (finitePulse A n k) j else 0

def gap (A : Chain) (n k j : ℕ) :=
  (A.op^k) pulse j - finitePulse A n k j

theorem gap_step (A : Chain) (n k j : ℕ) (hj : j < n) :
    gap A n (k+1) j = A.row (gap A n k) j := by
  unfold gap
  simp only [finitePulse,ite_eq_left hj,pow_succ',mul_apply_eq_comp,row_apply]
  cases j <;> simp only [Chain.row] <;> ring

/-- A k-step path visiting the first omitted shell n and ending at j
must take at least 2n−j steps. -/
theorem gap_zero (A : Chain) (n k j : ℕ) (h : k+j < 2*n) : gap A n k j = 0 := by
  induction k generalizing j with
  | zero => simp [gap,finitePulse]
  | succ k ih =>
    by_cases hj : j < n
    · rw [gap_step _ _ _ _ hj]
      cases j with
      | zero =>
        rw [Chain.row,ih 0 (by omega),ih 1 (by omega)]
        ring
      | succ j =>
        rw [Chain.row,ih j (by omega),ih (j+1) (by omega),ih (j+2) (by omega)]
        ring
    · unfold gap
      simp only [front A (k+1) j (by omega),finitePulse,ite_eq_right hj,sub_zero]

/-- At the earliest possible arrival only the shortest path contributes. -/
theorem first_path (A : Chain) {n : ℕ} (hn : 0 < n) (r j : ℕ) (h : j+r = n) :
    gap A n (n+r) j =
      (∏ i ∈ Finset.range n, A.down i) * ∏ i ∈ Finset.range r, A.up (j+i) := by
  induction r generalizing j with
  | zero =>
    have hj : j = n := by omega
    subst j
    simp only [Nat.add_zero,Finset.range_zero,Finset.prod_empty,mul_one,gap,arrival]
    have hz : finitePulse A n n n = 0 := by
      cases n with
      | zero => omega
      | succ m => simp [finitePulse]
    rw [hz,sub_zero]
  | succ r ih =>
    have step : gap A n (n+r+1) j = A.up j * gap A n (n+r) (j+1) := by
      rw [gap_step A n (n+r) j (by omega)]
      cases j with
      | zero =>
        rw [Chain.row,gap_zero A n (n+r) 0 (by omega),mul_zero,zero_add]
      | succ j =>
        rw [Chain.row,gap_zero A n (n+r) j (by omega),
          gap_zero A n (n+r) (j+1) (by omega),mul_zero,mul_zero,zero_add,zero_add]
    rw [Nat.add_succ,step,ih (j+1) (by omega),Finset.prod_range_succ']
    have shift : (∏ i ∈ Finset.range r, A.up (j+(i+1))) =
        ∏ i ∈ Finset.range r, A.up (j+1+i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [show j+(i+1) = j+1+i by omega]
    rw [shift,Nat.add_zero]
    ac_rfl

theorem first_echo (A : Chain) {n : ℕ} (hn : 0 < n) :
    moment A (2*n) - finitePulse A n (2*n) 0 =
    ∏ i ∈ Finset.range n, (A.down i * A.up i) := by
  rw [Finset.prod_mul_distrib,two_mul]
  simpa only [gap,moment,Nat.zero_add] using first_path A hn n 0 (Nat.zero_add n)

theorem cascade_echo (b β τ : ℝ) {n : ℕ} (hn : 0 < n) :
    response b β τ (2*n) - finitePulse (sampled b β τ) n (2*n) 0 =
      (-(τ^2 * (2-β) * (1+β)))^n * b^(n^2) := by
  rw [response_eq,first_echo _ hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,show (n+1)^2 = n^2 + (n+1) + n by ring,
      pow_add b, pow_add b, pow_succ (-(τ^2 * (2-β) * (1+β)))]
    simp only [sampled,tangent]
    ring

/-- The exact gain for a step matched to the first omitted scale.
It falls quadratically in the exponent despite the unbounded exact rank. -/
theorem dyadic_penalty {n : ℕ} (hn : 0 < n) :
    |response 2 0 ((2:ℝ)^n)⁻¹ (2*n) -
      finitePulse (sampled 2 0 ((2:ℝ)^n)⁻¹) n (2*n) 0| =
      (2:ℝ)⁻¹ ^ (n*(n-1)) := by
  rw [cascade_echo _ _ _ hn,abs_mul,abs_pow,abs_neg,abs_of_pos (by norm_num),
    abs_of_pos (by positivity)]
  rw [sub_zero,add_zero,mul_one,mul_pow,inv_pow,← pow_mul,inv_pow,← pow_mul,inv_pow]
  have he : n * 2 * n = n + n^2 + n*(n-1) := by
    cases n with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [he,pow_add (2:ℝ),pow_add (2:ℝ)]
  field_simp

/-- With a per-reading error radius ε, one common record through lag 2n
can fit both the full chain and its truncation exactly at this threshold. -/
theorem common_record_iff {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    (∃ y : ℕ → ℝ, ∀ k ≤ 2*n,
      |y k - response 2 0 ((2:ℝ)^n)⁻¹ k| ≤ ε ∧
      |y k - finitePulse (sampled 2 0 ((2:ℝ)^n)⁻¹) n k 0| ≤ ε) ↔
    (2:ℝ)⁻¹ ^ (n*(n-1)) ≤ 2*ε := by
  let A := sampled 2 0 ((2:ℝ)^n)⁻¹
  let x := response 2 0 ((2:ℝ)^n)⁻¹
  let z := fun k => finitePulse A n k 0
  rw [← dyadic_penalty hn]
  change (∃ y : ℕ → ℝ, ∀ k ≤ 2*n, |y k - x k| ≤ ε ∧ |y k - z k| ≤ ε) ↔
    |x (2*n) - z (2*n)| ≤ 2*ε
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨h1,h2⟩ := hy (2*n) le_rfl
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · intro h
    refine ⟨fun k => (x k + z k)/2, fun k hk => ?_⟩
    have hh : |x k - z k| ≤ 2*ε := by
      rcases hk.eq_or_lt with rfl | hlt
      · exact h
      · have hzero : x k - z k = 0 := by
          unfold x z
          rw [response_eq]
          exact gap_zero A n k 0 (by omega)
        rw [hzero,abs_zero]
        exact (abs_nonneg _).trans h
    rw [abs_le] at hh
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The rank-one control hides a real link. If shell one is clamped to its
steady value at the second update, the difference is quadratic or higher
in the pulse, and need not vanish for finite pulses. -/
theorem hidden_link (b τ r : ℝ) :
    let x := run b (-1) τ 1 r 0
    let d := τ * b * r * (3 + 2*r)
    run b (-1) τ 2 r 0 - (x + τ * (1 - (2*x-1))) =
      τ * d * (d - 2*(1-2*τ)*r) := by
  have h0 : run b (-1) τ 1 r 0 = 1 + (1-2*τ)*r := by
    simp [run,advance,field,input,output,pulse]
    ring
  have h1 : run b (-1) τ 1 r 1 = 1 + τ * b * r * (3+2*r) := by
    simp [run,advance,field,input,output,pulse]
    ring
  have hs : run b (-1) τ 2 r = advance b (-1) τ (run b (-1) τ 1 r) := by
    unfold run
    rw [Function.iterate_succ_apply']
  dsimp only
  rw [hs]
  simp only [advance,field,input,output,h0,h1,pow_zero]
  ring

/-- Turnover time at shell n gives this first difference at β = 0. -/
theorem turnover_echo {b : ℝ} (hb : 1 < b) {n : ℕ} (hn : 0 < n) :
    |response b 0 (b^n)⁻¹ (2*n) -
      finitePulse (sampled b 0 (b^n)⁻¹) n (2*n) 0| = (2 / b^n)^n := by
  have hp : 0 < b := by linarith
  rw [cascade_echo _ _ _ hn,abs_mul,abs_pow,abs_neg,sub_zero,add_zero,mul_one,
    abs_of_pos (by positivity),abs_of_pos (by positivity),sq n, pow_mul b n n,
    ← mul_pow]
  congr 1
  field_simp

/-- Conditional comparison with the K41 count. At wavenumber K = 2^n assume
the rate b^n obeys the two-thirds law and matches K²/Re. Counting K³ cells
and resolving the earliest pulse difference are distinct operations.
Viscosity is used to select the cutoff only, not in the shell vector field. -/
theorem cutoff_resolution {n : ℕ} (hn : 0 < n) {b R : ℝ} (hb : 1 < b)
    (rate : (b^n)^3 = ((2:ℝ)^n)^2)
    (balance : R * b^n = ((2:ℝ)^n)^2) :
    let δ := |response b 0 (b^n)⁻¹ (2*n) -
      finitePulse (sampled b 0 (b^n)⁻¹) n (2*n) 0|
    (((2:ℝ)^n)^3)^4 = R^9 ∧ δ^2 * R^n = ((2:ℝ)^n)^2 := by
  have hp : 0 < b := by linarith
  have hR : R = (b^n)^2 := by
    apply mul_right_cancel₀ (pow_ne_zero n hp.ne')
    rw [balance,← rate]
    ring
  dsimp only
  rw [hR,turnover_echo hb hn]
  constructor
  · rw [show (((2:ℝ)^n)^3)^4 = (((2:ℝ)^n)^2)^6 by ring,← rate]
    ring
  · rw [← pow_mul, Nat.mul_comm n 2, pow_mul,← mul_pow]
    rw [show (2/b^n)^2 * (b^n)^2 = 2^2 by field_simp,
      ← pow_mul, Nat.mul_comm 2 n,pow_mul]

end
end Unification.CascadeResponse

#print axioms Unification.CascadeResponse.balanced
#print axioms Unification.CascadeResponse.finite_energy
#print axioms Unification.CascadeResponse.budget
#print axioms Unification.CascadeResponse.energy_rate
#print axioms Unification.CascadeResponse.row_apply
#print axioms Unification.CascadeResponse.along_curve
#print axioms Unification.CascadeResponse.linearization
#print axioms Unification.CascadeResponse.front
#print axioms Unification.CascadeResponse.arrival
#print axioms Unification.CascadeResponse.observe
#print axioms Unification.CascadeResponse.hankel_kernel
#print axioms Unification.CascadeResponse.size_bound
#print axioms Unification.CascadeResponse.infinite_response
#print axioms Unification.CascadeResponse.one_way
#print axioms Unification.CascadeResponse.time_derivatives
#print axioms Unification.CascadeResponse.sampled_apply
#print axioms Unification.CascadeResponse.run_base
#print axioms Unification.CascadeResponse.pulse_derivative
#print axioms Unification.CascadeResponse.response_eq
#print axioms Unification.CascadeResponse.control_response
#print axioms Unification.CascadeResponse.model_derivative
#print axioms Unification.CascadeResponse.nonlinear_bound
#print axioms Unification.CascadeResponse.no_finite_model
#print axioms Unification.CascadeResponse.gap_step
#print axioms Unification.CascadeResponse.gap_zero
#print axioms Unification.CascadeResponse.first_path
#print axioms Unification.CascadeResponse.first_echo
#print axioms Unification.CascadeResponse.cascade_echo
#print axioms Unification.CascadeResponse.dyadic_penalty
#print axioms Unification.CascadeResponse.common_record_iff
#print axioms Unification.CascadeResponse.hidden_link
#print axioms Unification.CascadeResponse.turnover_echo
#print axioms Unification.CascadeResponse.cutoff_resolution
