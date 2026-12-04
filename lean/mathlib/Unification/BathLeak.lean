import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# BathLeak: a shadow coupled to a large bath loses energy at a rate set by coupling, not friction

The whole is infinite-dimensional; what we observe is a finite shadow. A finite whole returns what
the shadow lost (sister module `ShadowLeak`). Here is the explicit bath model in which the loss is
real.

## Model

One shadow oscillator (index `0`, frequency `ω 0`) is coupled with real strengths `c k` to `n` bath
oscillators (indices `1 … n`, frequencies `ω k`). In first-order complex amplitudes the coupled law
is a finite, linear, conservative system

    ȧ₀ = -i ω₀ a₀ - i Σₖ cₖ aₖ,        ȧₖ = -i ωₖ aₖ - i cₖ a₀,

that is `ẋ = -i H x` with `H` the Hermitian matrix `starBath ω c`. The total energy is
`‖x‖² = Σ |a|²`. A solution of the law is any differentiable `x : ℝ → BathState n` with
`HasDerivAt x (-i H (x t)) t` at every time (`IsBathSolution`). The solution with a given initial
state exists (`bathFlow`) and is unique (`bath_solution_unique`), so every theorem below is a
statement about the solution of the model, not about a chosen representative.

## What is proved

* `bath_total_conserved`: the total energy `Σ |a|²` is exactly constant in time. A Hermitian
  generator gives a unitary flow.
* `shadow_closed_conserves`: with the coupling deleted (the shadow's own closed law), the shadow
  energy `|a₀|²` is exactly conserved.
* `shadow_curvature`, `shadow_loss_rate_positive`, `shadow_loses_energy_initially`: with coupling,
  the shadow initially excited and the bath empty, the second derivative of `|a₀|²` at `t = 0` is
  `-2 Σₖ cₖ² < 0`. The shadow loses energy strictly at first, at a rate set by the coupling
  `Σ cₖ²`. There is no friction parameter anywhere in the model.
* `return_time_multiple`, `return_time_grows_with_depth`, `return_time_exceeds_any_bound`: an
  exact return of the shadow's energy puts every eigenmode carrying weight back in phase, so a
  return time is a multiple of the relative period `2π/Δω` of two present modes `Δω` apart, and no
  return occurs before `2π/Δω`. As the spacing `Δω` of the hidden modes goes to `0`, the earliest
  return time passes every bound. Returnable in principle, at a time that grows with depth.

## What is not proved, and what it means

* The permanent leak needs the infinite (continuum) bath limit, which this finite module does not
  take. The finite module shows the loss is coupling-set and that the closed shadow law conserves
  exactly; for a finite bath what the shadow lost is returnable in principle (`ShadowLeak`).
* Nothing here says the shadow gets its energy back within any physical time, and nothing here
  bounds how much of the lost energy is still away at a given time. What is proved about depth is
  exact and structural only: it constrains *exact* return times, given the spacing of the
  eigenmodes that carry weight. For an equally spaced bath with uniform coupling the eigenvalues
  of `starBath` are not exactly equally spaced, so that spacing is a hypothesis on the spectrum,
  not a theorem about `starBath`. A quantitative bound ("less than half of the lost energy is
  back before `T`"), and the Weisskopf-Wigner regime for `cₖ² = γ Δω / 2π` uniform in `n`, are
  not proved.

## Bridges

Lamb, Proc. London Math. Soc. 32, 208 (1900), doi 10.1112/plms/s1-32.1.208 (a string coupled to a
resonator loses energy to it); Ford, Kac and Mazur, J. Math. Phys. 6, 504 (1965),
doi 10.1063/1.1704304 (the coupled-oscillator bath as the model of a heat bath); Weisskopf and
Wigner (1930) for the golden-rule regime in which the loss rate is fixed by the coupling spectrum
and not by a friction coefficient. Only the elementary statements listed above are formalised.
-/

namespace Unification.BathLeak

open Matrix
open scoped InnerProductSpace

/-! ## The law and its solution -/

section General

variable {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

/-- Amplitudes of the shadow oscillator (index `0`) and of the `n` bath oscillators
(indices `1 … n`). -/
abbrev BathState (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

/-- The generator of the coupled law `ẋ = -i H x`, as a continuous real-linear map. -/
noncomputable def bathLaw (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    BathState n →L[ℝ] BathState n :=
  ContinuousLinearMap.restrictScalars ℝ
    (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
      (Matrix.of fun k j => -Complex.I * H k j) :
      EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1)))

theorem bathLaw_apply (y : BathState n) (k : Fin (n + 1)) :
    bathLaw H y k = -Complex.I * (H *ᵥ y) k := by
  have h : (Matrix.of fun k j => -Complex.I * H k j : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ y =
      -Complex.I • (H *ᵥ y) := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.of_apply]
    ring
  simp only [bathLaw, ContinuousLinearMap.coe_restrictScalars', Matrix.ofLp_toEuclideanCLM, h,
    Pi.smul_apply, smul_eq_mul]

/-- `x` solves the coupled law `ẋ = -i H x` at every time. -/
def IsBathSolution (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (x : ℝ → BathState n) : Prop :=
  ∀ t, HasDerivAt x (bathLaw H (x t)) t

/-- Post-composition with a real-linear map. -/
private theorem HasDerivAt.post_linear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : ℝ → F} {t : ℝ} {v : F} (h : HasDerivAt x v t) (L : F →L[ℝ] G) :
    HasDerivAt (fun t => L (x t)) (L v) t := by
  have h1 : HasFDerivAt (fun t => L (x t)) (L.comp (ContinuousLinearMap.toSpanSingleton ℝ v)) t :=
    L.hasFDerivAt.comp t h.hasFDerivAt
  exact HasDerivAt.congr_deriv h1.hasDerivAt (by simp)

/-- `t ↦ a * t` into `ℂ` has derivative `a`. -/
private theorem hasDerivAt_cmul (a : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => a * (t : ℂ)) a t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    have h1 := HasDerivAt.post_linear (hasDerivAt_id' t) Complex.ofRealCLM
    simpa [Complex.ofRealCLM_apply, map_one] using h1
  simpa [mul_one] using h.const_mul a

/-- A coordinate of a differentiable state is differentiable. -/
private theorem hasDerivAt_component {x : ℝ → BathState n} {t : ℝ} {v : BathState n}
    (h : HasDerivAt x v t) (k : Fin (n + 1)) : HasDerivAt (fun t => x t k) (v k) t := by
  simpa using HasDerivAt.post_linear h ((EuclideanSpace.proj k).restrictScalars ℝ)

private theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).re) f'.re t :=
  HasDerivAt.post_linear h Complex.reCLM

private theorem hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).im) f'.im t :=
  HasDerivAt.post_linear h Complex.imCLM

private theorem hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * ((f t).re * f'.re + (f t).im * f'.im)) t := by
  have h1 : HasDerivAt (fun t => (f t).re ^ 2) (2 * (f t).re * f'.re) t := by
    convert (hasDerivAt_re h).pow 2 using 1 <;> ring
  have h2 : HasDerivAt (fun t => (f t).im ^ 2) (2 * (f t).im * f'.im) t := by
    convert (hasDerivAt_im h).pow 2 using 1 <;> ring
  have h3 : HasDerivAt (fun t => (f t).re ^ 2 + (f t).im ^ 2)
      (2 * (f t).re * f'.re + 2 * (f t).im * f'.im) t := h1.add h2
  have hfn : (fun u : ℝ => (f u).re ^ 2 + (f u).im ^ 2) = (fun u => ‖f u‖ ^ 2) :=
    funext fun u => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← hfn]
  exact HasDerivAt.congr_deriv h3 (by ring)

/-- Uniqueness of the linear law: two global solutions with the same state at time `0` coincide. -/
theorem bath_solution_unique {x y : ℝ → BathState n} (hx : IsBathSolution H x)
    (hy : IsBathSolution H y) (h0 : x 0 = y 0) : x = y :=
  ODE_solution_unique_univ (E := BathState n) (v := fun _ y => bathLaw H y)
    (s := fun _ => Set.univ) (K := ‖bathLaw H‖₊)
    (fun _ => (bathLaw H).lipschitzWith.lipschitzOnWith)
    (fun t => ⟨hx t, Set.mem_univ _⟩) (fun t => ⟨hy t, Set.mem_univ _⟩) h0

/-- The flow of a Hermitian generator: each eigenmode of `H` turns at its own eigenvalue. -/
noncomputable def bathFlow (hH : Matrix.IsHermitian H) (x₀ : BathState n) : ℝ → BathState n :=
  fun t => ∑ j, Complex.exp ((-Complex.I *
      Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) * (t : ℂ)) •
    (Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ j • Matrix.IsHermitian.eigenvectorBasis hH j

theorem bathFlow_zero (hH : Matrix.IsHermitian H) (x₀ : BathState n) : bathFlow hH x₀ 0 = x₀ := by
  have h1 : ∀ j : Fin (n + 1), Complex.exp ((-Complex.I *
      Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) * ((0 : ℝ) : ℂ)) •
      ((Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ j •
        Matrix.IsHermitian.eigenvectorBasis hH j) =
      (Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ j •
        Matrix.IsHermitian.eigenvectorBasis hH j := by
    intro j
    have h2 : Complex.exp ((-Complex.I *
        Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) * ((0 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [h2, one_smul]
  rw [bathFlow]
  show (∑ j, _) = x₀
  rw [Finset.sum_congr rfl fun j _ => h1 j, OrthonormalBasis.sum_repr _ x₀]

/-- The generator is linear in the amplitude. -/
theorem bathLaw_smul (y : BathState n) (z : ℂ) (k : Fin (n + 1)) :
    bathLaw H (z • y) k = z * bathLaw H y k := by
  rw [bathLaw_apply, bathLaw_apply, WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem bathLaw_smul' (y : BathState n) (z : ℂ) : bathLaw H (z • y) = z • bathLaw H y := by
  classical
  refine PiLp.ext fun k => ?_
  rw [bathLaw_smul, PiLp.smul_apply, smul_eq_mul]

/-- The generator acts on an eigenmode by multiplying with `-i` times its eigenvalue. -/
theorem bathLaw_eigenmode (hH : Matrix.IsHermitian H) (j : Fin (n + 1)) (z : ℂ) :
    bathLaw H (z • Matrix.IsHermitian.eigenvectorBasis hH j) =
      (z * (-Complex.I * Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j))) •
        Matrix.IsHermitian.eigenvectorBasis hH j := by
  classical
  refine PiLp.ext fun k => ?_
  rw [bathLaw_smul, bathLaw_apply, Matrix.IsHermitian.mulVec_eigenvectorBasis hH j,
    Pi.smul_apply, RCLike.real_smul_eq_coe_mul (K := ℂ), PiLp.smul_apply, smul_eq_mul]
  show z * (-Complex.I * (Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j) *
      (Matrix.IsHermitian.eigenvectorBasis hH j : BathState n) k)) = _
  ring

theorem hasDerivAt_bathFlow (hH : Matrix.IsHermitian H) (x₀ : BathState n) (t : ℝ) :
    HasDerivAt (bathFlow hH x₀) (bathLaw H (bathFlow hH x₀ t)) t := by
  have hterm : ∀ j : Fin (n + 1), HasDerivAt
      (fun u : ℝ => Complex.exp ((-Complex.I *
          Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) * (u : ℂ)) •
        ((Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ j •
          Matrix.IsHermitian.eigenvectorBasis hH j))
      (bathLaw H (Complex.exp ((-Complex.I *
          Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) * (t : ℂ)) •
        ((Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ j •
          Matrix.IsHermitian.eigenvectorBasis hH j))) t := by
    intro j
    have h1 : HasDerivAt (fun u : ℝ => Complex.exp ((-Complex.I *
          Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) * (u : ℂ)))
        (Complex.exp ((-Complex.I * Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) *
          (t : ℂ)) * (-Complex.I * Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j))) t :=
      (hasDerivAt_cmul
        (-Complex.I * Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) t).cexp
    refine HasDerivAt.congr_deriv
      (h1.smul (hasDerivAt_const t ((Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ j •
        Matrix.IsHermitian.eigenvectorBasis hH j))) ?_
    rw [smul_zero, zero_add, bathLaw_smul', bathLaw_eigenmode hH j, smul_smul, smul_smul]
    congr 1
    ring
  rw [bathFlow]
  refine HasDerivAt.congr_deriv (HasDerivAt.fun_sum fun j _ => hterm j) ?_
  simp only [map_sum]

theorem isBathSolution_bathFlow (hH : Matrix.IsHermitian H) (x₀ : BathState n) :
    IsBathSolution H (bathFlow hH x₀) := fun t => hasDerivAt_bathFlow hH x₀ t

/-- Coordinates of the flow in the eigenbasis of `H`: mode `j` only turns, at `eigenvalues j`. -/
theorem repr_bathFlow (hH : Matrix.IsHermitian H) (x₀ : BathState n) (t : ℝ) (j : Fin (n + 1)) :
    (Matrix.IsHermitian.eigenvectorBasis hH).repr (bathFlow hH x₀ t) j =
      Complex.exp ((-Complex.I * Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) *
        (t : ℂ)) * (Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ j := by
  classical
  rw [bathFlow, map_sum]
  have hterm : ∀ i : Fin (n + 1),
      (Matrix.IsHermitian.eigenvectorBasis hH).repr (Complex.exp ((-Complex.I *
          Complex.ofReal (Matrix.IsHermitian.eigenvalues hH i)) * (t : ℂ)) •
        ((Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ i •
          Matrix.IsHermitian.eigenvectorBasis hH i)) j =
      if j = i
      then Complex.exp ((-Complex.I * Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) *
        (t : ℂ)) * (Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ j
      else 0 := by
    intro i
    simp only [map_smul, OrthonormalBasis.repr_self, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul]
    by_cases hij : j = i <;> simp [hij]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [Finset.sum_ite_eq Finset.univ j (fun i => Complex.exp ((-Complex.I *
      Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) * (t : ℂ)) *
      (Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ j), if_pos (Finset.mem_univ j)]

/-- Every solution is the flow of its own initial state. -/
theorem IsBathSolution.eq_bathFlow (hH : Matrix.IsHermitian H) {x : ℝ → BathState n}
    (hx : IsBathSolution H x) : x = bathFlow hH (x 0) :=
  bath_solution_unique hx (isBathSolution_bathFlow hH _) (bathFlow_zero hH _).symm

/-- The total energy is the sum `Σ |aₖ|²` of the mode energies. -/
theorem total_energy_eq_sum (y : BathState n) : ‖y‖ ^ 2 = ∑ k, ‖y k‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq y

/-- The flow is unitary: it preserves the total energy. -/
theorem bathFlow_norm_sq (hH : Matrix.IsHermitian H) (x₀ : BathState n) (t : ℝ) :
    ‖bathFlow hH x₀ t‖ ^ 2 = ‖x₀‖ ^ 2 := by
  classical
  -- In the eigenbasis each mode `j` has amplitude `exp (-i λⱼ t) * rⱼ`, of modulus `|rⱼ|`.
  set v : BathState n := WithLp.toLp 2 (fun j => Complex.exp ((-Complex.I *
      Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) * (t : ℂ)) *
      (Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ j) with hvdef
  have hrepr : (Matrix.IsHermitian.eigenvectorBasis hH).repr (bathFlow hH x₀ t) = v := by
    rw [hvdef]
    refine PiLp.ext fun j => ?_
    exact repr_bathFlow hH x₀ t j
  have hn : ∀ y : BathState n, ‖(Matrix.IsHermitian.eigenvectorBasis hH).repr y‖ = ‖y‖ :=
    fun y => LinearIsometryEquiv.norm_map _ y
  have h1 : ∀ j : Fin (n + 1), ‖Complex.exp ((-Complex.I *
      Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) * (t : ℂ))‖ = 1 := by
    intro j
    rw [Complex.norm_exp]
    simp
  rw [← hn (bathFlow hH x₀ t), hrepr, total_energy_eq_sum, ← hn,
    total_energy_eq_sum ((Matrix.IsHermitian.eigenvectorBasis hH).repr x₀)]
  refine Finset.sum_congr rfl fun k _ => ?_
  show ‖Complex.exp ((-Complex.I *
      Complex.ofReal (Matrix.IsHermitian.eigenvalues hH k)) * (t : ℂ)) *
      (Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ k‖ ^ 2 =
    ‖(Matrix.IsHermitian.eigenvectorBasis hH).repr x₀ k‖ ^ 2
  rw [norm_mul, h1 k, one_mul]

/-- **Target 1. The total energy is exactly conserved.** For any Hermitian generator and any
solution of the coupled law, `‖x t‖² = Σ |aₖ (t)|²` equals its initial value at every time: a
Hermitian generator gives a unitary flow. Nothing is lost by the whole. -/
theorem bath_total_conserved (hH : Matrix.IsHermitian H) {x : ℝ → BathState n}
    (hx : IsBathSolution H x) (t : ℝ) : ‖x t‖ ^ 2 = ‖x 0‖ ^ 2 := by
  rw [IsBathSolution.eq_bathFlow hH hx, bathFlow_zero hH _]
  exact bathFlow_norm_sq hH _ t

#print axioms bath_solution_unique
#print axioms isBathSolution_bathFlow
#print axioms repr_bathFlow
#print axioms bath_total_conserved

end General

/-! ## The closed shadow law conserves exactly -/

section Closed

variable {n : ℕ}

/-- With the coupling deleted, the generator is diagonal: each amplitude turns at its own
frequency and nothing is exchanged. -/
def closedLaw (ω : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun k => (ω k : ℂ)

theorem closedLaw_mulVec_zero (ω : Fin (n + 1) → ℝ) (y : Fin (n + 1) → ℂ) :
    (closedLaw ω *ᵥ y) 0 = (ω 0 : ℂ) * y 0 := by
  simp [closedLaw, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

/-- **Target 2. The closed shadow law conserves exactly.** With the coupling deleted, the shadow
energy `|a₀|²` is constant in time: the amplitude only turns at its own frequency `ω 0`. -/
theorem shadow_closed_conserves (ω : Fin (n + 1) → ℝ) {x : ℝ → BathState n}
    (hx : IsBathSolution (closedLaw ω) x) (t : ℝ) : ‖x t 0‖ ^ 2 = ‖x 0 0‖ ^ 2 := by
  classical
  -- The shadow amplitude solves `ż = L z` in `ℂ`, with `L z = -i ω₀ z`.
  have hz : ∀ t : ℝ, HasDerivAt (fun t => x t 0)
      (ContinuousLinearMap.mul ℝ ℂ (-Complex.I * (ω 0 : ℂ)) (x t 0)) t := by
    intro t
    refine HasDerivAt.congr_deriv (hasDerivAt_component (hx t) 0) ?_
    rw [bathLaw_apply, closedLaw_mulVec_zero]
    simp only [ContinuousLinearMap.mul_apply']
    ring
  have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp ((-Complex.I * (ω 0 : ℂ)) * (t : ℂ)) *
      x 0 0)
      (ContinuousLinearMap.mul ℝ ℂ (-Complex.I * (ω 0 : ℂ))
        (Complex.exp ((-Complex.I * (ω 0 : ℂ)) * (t : ℂ)) * x 0 0)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((-Complex.I * (ω 0 : ℂ)) * (t : ℂ)))
        (Complex.exp ((-Complex.I * (ω 0 : ℂ)) * (t : ℂ)) * (-Complex.I * (ω 0 : ℂ))) t :=
      (hasDerivAt_cmul (-Complex.I * (ω 0 : ℂ)) t).cexp
    refine HasDerivAt.congr_deriv (h1.mul_const (x 0 0)) ?_
    simp only [ContinuousLinearMap.mul_apply']
    ring
  have hzero : (fun t : ℝ => x t 0) 0 =
      (fun t : ℝ => Complex.exp ((-Complex.I * (ω 0 : ℂ)) * (t : ℂ)) * x 0 0) 0 := by
    simp
  have heq := ODE_solution_unique_univ (E := ℂ)
    (v := fun _ y => ContinuousLinearMap.mul ℝ ℂ (-Complex.I * (ω 0 : ℂ)) y)
    (s := fun _ => Set.univ) (K := ‖ContinuousLinearMap.mul ℝ ℂ (-Complex.I * (ω 0 : ℂ))‖₊)
    (fun _ => (ContinuousLinearMap.mul ℝ ℂ (-Complex.I * (ω 0 : ℂ))).lipschitzWith.lipschitzOnWith)
    (fun t => ⟨hz t, Set.mem_univ _⟩) (fun t => ⟨hc t, Set.mem_univ _⟩) hzero
  have hval : x t 0 =
      Complex.exp ((-Complex.I * (ω 0 : ℂ)) * (t : ℂ)) * x 0 0 := congrFun heq t
  rw [hval, norm_mul, Complex.norm_exp]
  simp

#print axioms shadow_closed_conserves

end Closed

/-! ## The coupled shadow loses energy at first -/

section Loss

variable {n : ℕ}

/-- The star bath: index `0` is the shadow oscillator, `1 … n` the bath oscillators. The
coupling `c k` links the shadow to bath oscillator `k` and nothing else. -/
def starBath (ω c : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => if i = j then (ω i : ℂ)
    else if j = 0 then (c i : ℂ) else if i = 0 then (c j : ℂ) else 0

theorem starBath_symm (ω c : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    starBath ω c i j = starBath ω c j i := by
  simp only [starBath]
  split_ifs <;> simp_all

theorem starBath_real (ω c : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    star (starBath ω c i j) = starBath ω c i j := by
  simp only [starBath]
  split_ifs <;> simp_all

theorem starBath_isHermitian (ω c : Fin (n + 1) → ℝ) : (starBath ω c).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [starBath_symm]
  exact starBath_real ω c i j

theorem starBath_mulVec_zero (ω c : Fin (n + 1) → ℝ) (y : Fin (n + 1) → ℂ) :
    (starBath ω c *ᵥ y) 0 =
      (ω 0 : ℂ) * y 0 + ∑ k ∈ Finset.univ.erase 0, (c k : ℂ) * y k := by
  have h : ∀ k ∈ Finset.univ.erase 0, starBath ω c 0 k * y k = (c k : ℂ) * y k := by
    intro k hk
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    rw [starBath, if_neg (Ne.symm hk0), if_neg hk0, if_pos rfl]
  have hins : (0 : Fin (n + 1)) ∉ Finset.univ.erase 0 := by simp
  show (∑ j ∈ Finset.univ, starBath ω c 0 j * y j) = _
  rw [← Finset.insert_erase (Finset.mem_univ (0 : Fin (n + 1))), Finset.sum_insert hins,
    Finset.sum_congr rfl h]
  simp [starBath]

theorem starBath_mulVec_pos (ω c : Fin (n + 1) → ℝ) (y : Fin (n + 1) → ℂ) {k : Fin (n + 1)}
    (hk : k ≠ 0) :
    (starBath ω c *ᵥ y) k = (ω k : ℂ) * y k + (c k : ℂ) * y 0 := by
  have h : ∀ j ∈ Finset.univ.erase 0,
      starBath ω c k j * y j = if k = j then (ω k : ℂ) * y j else 0 := by
    intro j hj
    have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
    by_cases hkj : k = j
    · simp [starBath, hkj]
    · rw [starBath, if_neg hkj, if_neg hj0, if_neg hk]
      simp [hkj]
  have hins : (0 : Fin (n + 1)) ∉ Finset.univ.erase 0 := by simp
  show (∑ j ∈ Finset.univ, starBath ω c k j * y j) = _
  rw [← Finset.insert_erase (Finset.mem_univ (0 : Fin (n + 1))), Finset.sum_insert hins,
    Finset.sum_congr rfl h]
  have hk0 : starBath ω c k 0 = (c k : ℂ) := by
    rw [starBath, if_neg hk]
    simp
  rw [hk0]
  have hkmem : k ∈ Finset.univ.erase 0 := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
  rw [Finset.sum_ite_eq (Finset.univ.erase 0) k (fun j => (ω k : ℂ) * y j), if_pos hkmem]
  ring

/-- What the shadow feeds on: `S t = ω₀ a₀ (t) + Σₖ cₖ aₖ (t)`. -/
private def feed (ω c : Fin (n + 1) → ℝ) (x : ℝ → BathState n) : ℝ → ℂ :=
  fun t => (ω 0 : ℂ) * x t 0 + ∑ k ∈ Finset.univ.erase 0, (c k : ℂ) * x t k

/-- The first derivative `ȧ₀` of the shadow amplitude along a solution. -/
private def shadowDot (ω c : Fin (n + 1) → ℝ) (x : ℝ → BathState n) : ℝ → ℂ :=
  fun t => -Complex.I * feed ω c x t

/-- The second derivative `ä₀` of the shadow amplitude along a solution. -/
private def shadowDDot (ω c : Fin (n + 1) → ℝ) (x : ℝ → BathState n) : ℝ → ℂ :=
  fun t => -Complex.I * ((ω 0 : ℂ) * shadowDot ω c x t +
    ∑ k ∈ Finset.univ.erase 0, (c k : ℂ) *
      (-Complex.I * ((ω k : ℂ) * x t k + (c k : ℂ) * x t 0)))

/-- The derivatives of the shadow energy for the coupled bath, as explicit functions. `G` is the
first derivative of `|a₀|²`, `G'` the second; the value `G' 0` is `-2 Σ cₖ²`. -/
private theorem shadow_derivatives (ω c : Fin (n + 1) → ℝ) {x : ℝ → BathState n}
    (hx : IsBathSolution (starBath ω c) x) (h0 : x 0 0 = 1)
    (h0b : ∀ k : Fin (n + 1), k ≠ 0 → x 0 k = 0) :
    ∃ G G' : ℝ → ℝ, (∀ t, HasDerivAt (fun s => ‖x s 0‖ ^ 2) (G t) t) ∧
      (∀ t, HasDerivAt G (G' t) t) ∧ Continuous G' ∧ G 0 = 0 ∧
      G' 0 = -2 * ∑ k ∈ Finset.univ.erase 0, (c k : ℝ) ^ 2 := by
  classical
  have hcomp : ∀ (t : ℝ) (k : Fin (n + 1)),
      HasDerivAt (fun t => x t k) (bathLaw (starBath ω c) (x t) k) t :=
    fun t k => hasDerivAt_component (hx t) k
  have hD0 : ∀ t, bathLaw (starBath ω c) (x t) 0 = shadowDot ω c x t := by
    intro t
    rw [shadowDot, bathLaw_apply, starBath_mulVec_zero, feed]
  have hDk : ∀ (t : ℝ) (k : Fin (n + 1)) (hk : k ≠ 0),
      bathLaw (starBath ω c) (x t) k =
        -Complex.I * ((ω k : ℂ) * x t k + (c k : ℂ) * x t 0) := by
    intro t k hk
    rw [bathLaw_apply, starBath_mulVec_pos ω c (x t) hk]
  -- Derivatives.
  have hdot : ∀ t, HasDerivAt (shadowDot ω c x) (shadowDDot ω c x t) t := by
    intro t
    have hsum' : HasDerivAt (fun u => ∑ k ∈ Finset.univ.erase 0, (c k : ℂ) * x u k)
        (∑ k ∈ Finset.univ.erase 0, (c k : ℂ) * bathLaw (starBath ω c) (x t) k) t := by
      refine HasDerivAt.fun_sum (u := Finset.univ.erase 0) fun k hk => ?_
      exact HasDerivAt.congr_deriv
        ((hasDerivAt_const t (c k : ℂ)).mul (hcomp t k)) (by simp only [zero_mul, zero_add])
    have hfeed : HasDerivAt (feed ω c x)
        ((ω 0 : ℂ) * bathLaw (starBath ω c) (x t) 0 +
          ∑ k ∈ Finset.univ.erase 0, (c k : ℂ) * bathLaw (starBath ω c) (x t) k) t :=
      HasDerivAt.congr_deriv
        (((hasDerivAt_const t (ω 0 : ℂ)).mul (hcomp t 0)).add hsum')
        (by simp only [zero_mul, zero_add])
    refine HasDerivAt.congr_deriv ((hasDerivAt_const t (-Complex.I)).mul hfeed) ?_
    simp only [zero_mul, zero_add]
    rw [shadowDDot, hD0 t]
    have hs : (∑ k ∈ Finset.univ.erase 0, (c k : ℂ) * bathLaw (starBath ω c) (x t) k) =
        ∑ k ∈ Finset.univ.erase 0, (c k : ℂ) *
          (-Complex.I * ((ω k : ℂ) * x t k + (c k : ℂ) * x t 0)) :=
      Finset.sum_congr rfl fun k hk => by rw [hDk t k (Finset.ne_of_mem_erase hk)]
    rw [hs]
  have hre : ∀ t, HasDerivAt (fun t => (x t 0).re) (shadowDot ω c x t).re t := fun t =>
    HasDerivAt.congr_deriv (hasDerivAt_re (hcomp t 0)) (by rw [hD0 t])
  have him : ∀ t, HasDerivAt (fun t => (x t 0).im) (shadowDot ω c x t).im t := fun t =>
    HasDerivAt.congr_deriv (hasDerivAt_im (hcomp t 0)) (by rw [hD0 t])
  have hxcont : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hcontD : Continuous (shadowDot ω c x) :=
    continuous_iff_continuousAt.2 fun t => (hdot t).continuousAt
  have hcontQ : Continuous (shadowDDot ω c x) := by
    unfold shadowDDot
    fun_prop
  -- Values at `t = 0`: the shadow is excited, the bath empty.
  have hz0 : ∀ k ∈ Finset.univ.erase 0, (c k : ℂ) * x 0 k = 0 := by
    intro k hk
    rw [h0b k (by simpa using hk)]
    ring
  have hfeed0 : feed ω c x 0 = (ω 0 : ℂ) := by
    show (ω 0 : ℂ) * x 0 0 + ∑ k ∈ Finset.univ.erase 0, (c k : ℂ) * x 0 k = _
    rw [h0, mul_one, Finset.sum_eq_zero hz0, add_zero]
  have hdot0 : shadowDot ω c x 0 = -Complex.I * (ω 0 : ℂ) := by
    show -Complex.I * feed ω c x 0 = _
    rw [hfeed0]
  have hDr : (shadowDot ω c x 0).re = 0 := by
    rw [hdot0, Complex.mul_re]
    simp
  have hDi : (shadowDot ω c x 0).im = -(ω 0) := by
    rw [hdot0, Complex.mul_im]
    simp
  have hsum : ∑ k ∈ Finset.univ.erase 0, (c k : ℂ) *
      (-Complex.I * ((ω k : ℂ) * x 0 k + (c k : ℂ) * 1)) =
      -Complex.I * ∑ k ∈ Finset.univ.erase 0, ((c k : ℝ) ^ 2 : ℂ) := by
    have hz : ∀ k ∈ Finset.univ.erase 0, (c k : ℂ) *
        (-Complex.I * ((ω k : ℂ) * x 0 k + (c k : ℂ) * 1)) =
        -Complex.I * ((c k : ℝ) ^ 2 : ℂ) := by
      intro k hk
      rw [h0b k (by simpa using hk), mul_add, mul_zero, mul_one]
      have hc2 : (((c k : ℝ) ^ 2 : ℂ)) = (c k : ℂ) * (c k : ℂ) := by
        push_cast
        ring
      rw [hc2]
      ring
    rw [Finset.sum_congr rfl hz, ← Finset.mul_sum]
  have hddot0 : shadowDDot ω c x 0 =
      -(((ω 0 : ℝ) ^ 2 + ∑ k ∈ Finset.univ.erase 0, (c k : ℝ) ^ 2 : ℝ) : ℂ) := by
    show -Complex.I * ((ω 0 : ℂ) * shadowDot ω c x 0 +
      ∑ k ∈ Finset.univ.erase 0, (c k : ℂ) *
        (-Complex.I * ((ω k : ℂ) * x 0 k + (c k : ℂ) * x 0 0))) = _
    rw [hdot0, h0, hsum]
    rw [Complex.ofReal_add, Complex.ofReal_pow]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hQr : (shadowDDot ω c x 0).re =
      -((ω 0 : ℝ) ^ 2 + ∑ k ∈ Finset.univ.erase 0, (c k : ℝ) ^ 2) := by
    rw [hddot0, Complex.neg_re, Complex.ofReal_re]
  have hQi : (shadowDDot ω c x 0).im = 0 := by
    rw [hddot0, Complex.neg_im, Complex.ofReal_im, neg_zero]
  refine ⟨fun t => 2 * ((x t 0).re * (shadowDot ω c x t).re +
      (x t 0).im * (shadowDot ω c x t).im),
    fun t => 2 * ((shadowDot ω c x t).re * (shadowDot ω c x t).re +
      (x t 0).re * (shadowDDot ω c x t).re +
      ((shadowDot ω c x t).im * (shadowDot ω c x t).im +
        (x t 0).im * (shadowDDot ω c x t).im)), ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact HasDerivAt.congr_deriv (hasDerivAt_normSq (hcomp t 0)) (by rw [hD0 t])
  · intro t
    have h1 := (hre t).mul (hasDerivAt_re (hdot t))
    have h2 := (him t).mul (hasDerivAt_im (hdot t))
    exact HasDerivAt.congr_deriv ((h1.add h2).const_mul 2) (by ring)
  · have hx0 : Continuous fun t => x t 0 := by fun_prop
    have h1 : Continuous fun t => (shadowDot ω c x t).re :=
      Complex.continuous_re.comp hcontD
    have h2 : Continuous fun t => (shadowDot ω c x t).im :=
      Complex.continuous_im.comp hcontD
    have h5 : Continuous fun t => (shadowDDot ω c x t).re :=
      Complex.continuous_re.comp hcontQ
    have h6 : Continuous fun t => (shadowDDot ω c x t).im :=
      Complex.continuous_im.comp hcontQ
    have h7 : Continuous fun t => (x t 0).re := Complex.continuous_re.comp hx0
    have h8 : Continuous fun t => (x t 0).im := Complex.continuous_im.comp hx0
    fun_prop
  · -- `G 0 = 0`
    simp only [h0, hDr, hDi]
    simp
  · -- `G' 0 = -2 Σ cₖ²`
    simp only [h0, hDr, hDi, hQr, hQi, Complex.one_re, Complex.one_im]
    ring

/-- **Target 3 (the curvature at `t = 0`).** With coupling, the shadow initially excited
(`a₀ (0) = 1`) and the bath empty, the second derivative of the shadow energy `|a₀|²` at `t = 0`
is `-2 Σₖ cₖ²`. It is set by the coupling alone: no frequency and no friction parameter enters. -/
theorem shadow_curvature (ω c : Fin (n + 1) → ℝ) {x : ℝ → BathState n}
    (hx : IsBathSolution (starBath ω c) x) (h0 : x 0 0 = 1)
    (h0b : ∀ k : Fin (n + 1), k ≠ 0 → x 0 k = 0) :
    HasDerivAt (fun t => deriv (fun s => ‖x s 0‖ ^ 2) t)
      (-2 * ∑ k ∈ Finset.univ.erase 0, (c k : ℝ) ^ 2) 0 := by
  obtain ⟨G, G', hE, hG, -, -, hG'0⟩ := shadow_derivatives ω c hx h0 h0b
  have hdev : ∀ t : ℝ, deriv (fun s => ‖x s 0‖ ^ 2) t = G t := fun t => (hE t).deriv
  exact HasDerivAt.congr_of_eventuallyEq (HasDerivAt.congr_deriv (hG 0) hG'0)
    (Filter.Eventually.of_forall hdev)

/-- The curvature `-2 Σ cₖ²` is strictly negative as soon as some coupling is nonzero. -/
theorem shadow_loss_rate_positive (ω c : Fin (n + 1) → ℝ)
    (hc : ∃ k : Fin (n + 1), k ≠ 0 ∧ c k ≠ 0) :
    0 < ∑ k ∈ Finset.univ.erase 0, (c k : ℝ) ^ 2 := by
  obtain ⟨k, hk0, hkc⟩ := hc
  exact Finset.sum_pos' (fun k _ => sq_nonneg (c k))
    ⟨k, Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ _⟩, sq_pos_of_ne_zero hkc⟩

/-- **Target 3 (the shadow loses energy at first).** With coupling `c ≠ 0`, the shadow initially
excited and the bath empty, there is a time `ε > 0` up to which the shadow energy `|a₀ (t)|²` is
strictly below its initial value for every `t ∈ (0, ε)`. The whole conserves exactly
(`bath_total_conserved`); the difference sits in the bath. -/
theorem shadow_loses_energy_initially (ω c : Fin (n + 1) → ℝ)
    (hc : ∃ k : Fin (n + 1), k ≠ 0 ∧ c k ≠ 0) {x : ℝ → BathState n}
    (hx : IsBathSolution (starBath ω c) x) (h0 : x 0 0 = 1)
    (h0b : ∀ k : Fin (n + 1), k ≠ 0 → x 0 k = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, ‖x t 0‖ ^ 2 < ‖x 0 0‖ ^ 2 := by
  obtain ⟨G, G', hE, hG, hG'cont, hG0, hG'0⟩ := shadow_derivatives ω c hx h0 h0b
  have hC : 0 < ∑ k ∈ Finset.univ.erase 0, (c k : ℝ) ^ 2 := shadow_loss_rate_positive ω c hc
  -- `G' < -Σ cₖ²` on a right neighbourhood `(0, δ)` of `0`.
  have hc0 : ContinuousAt G' 0 := hG'cont.continuousAt
  obtain ⟨δ, hδ, hδball⟩ :=
    Metric.continuousAt_iff.mp hc0 (∑ k ∈ Finset.univ.erase 0, (c k : ℝ) ^ 2) hC
  have hneg : ∀ t ∈ Set.Ioo 0 δ,
      G' t < -(∑ k ∈ Finset.univ.erase 0, (c k : ℝ) ^ 2) := by
    intro t ht
    have hn0 : dist t 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
    have h1 := hδball hn0
    rw [Real.dist_eq, hG'0, abs_lt] at h1
    linarith
  -- `G < 0` on `(0, δ)`: the mean value theorem on `[0, t]`.
  have hGneg : ∀ t ∈ Set.Ioo 0 δ, G t < 0 := by
    intro t ht
    obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope (a := 0) (b := t)
      (hfc := fun u _ => (hG u).continuousAt.continuousWithinAt) (hab := ht.1)
      (hff' := fun u _ => hG u)
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have hval : G t = G' s * t := by
      rw [hsl, sub_zero, hG0, sub_zero, div_mul_cancel₀ _ ht0]
    rw [hval]
    have hsneg : G' s < 0 :=
      lt_trans (hneg s ⟨hs.1, lt_trans hs.2 ht.2⟩) (neg_lt_zero.mpr hC)
    exact mul_neg_of_neg_of_pos hsneg ht.1
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope (a := 0) (b := t)
    (hfc := fun u _ => (hE u).continuousAt.continuousWithinAt) (hab := ht.1)
    (hff' := fun u _ => hE u)
  have ht0 : t ≠ 0 := ne_of_gt ht.1
  have hval : ‖x t 0‖ ^ 2 - ‖x 0 0‖ ^ 2 = G s * t := by
    rw [hsl, sub_zero, div_mul_cancel₀ _ ht0]
  have hlt : ‖x t 0‖ ^ 2 - ‖x 0 0‖ ^ 2 < 0 := by
    rw [hval]
    exact mul_neg_of_neg_of_pos (hGneg s ⟨hs.1, lt_trans hs.2 ht.2⟩) ht.1
  linarith

#print axioms shadow_curvature
#print axioms shadow_loss_rate_positive
#print axioms shadow_loses_energy_initially

end Loss

/-! ## Return is in principle, at a time that grows with depth -/

section Return

variable {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

/-- If the shadow's energy is entirely back at time `T` (the bath being initially empty), the
whole state is back up to a phase: total energy is conserved, so the bath is empty again. -/
theorem shadow_regain_is_return (hH : Matrix.IsHermitian H) {x : ℝ → BathState n}
    (hx : IsBathSolution H x) {T : ℝ}
    (hempty : ∀ k : Fin (n + 1), k ≠ 0 → x 0 k = 0)
    (hback : ‖x T 0‖ ^ 2 = ‖x 0 0‖ ^ 2) :
    ∃ θ : ℝ, x T = Complex.exp (-Complex.I * ((θ : ℝ) : ℂ)) • x 0 := by
  classical
  have hsum : ∀ y : BathState n, (∑ k, ‖y k‖ ^ 2) = ‖y 0‖ ^ 2 +
      ∑ k ∈ Finset.univ.erase 0, ‖y k‖ ^ 2 := by
    intro y
    rw [← Finset.insert_erase (Finset.mem_univ (0 : Fin (n + 1))),
      Finset.sum_insert (by simp)]
    simp
  have hz0 : ∑ k ∈ Finset.univ.erase 0, ‖x 0 k‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hempty k (Finset.ne_of_mem_erase hk)]; simp
  have h1 : ‖x T‖ ^ 2 = ‖x T 0‖ ^ 2 := by
    rw [bath_total_conserved hH hx T, total_energy_eq_sum (x 0), hsum (x 0), hz0, add_zero, hback]
  have hzT : ∑ k ∈ Finset.univ.erase 0, ‖x T k‖ ^ 2 = 0 := by
    rw [total_energy_eq_sum (x T), hsum (x T)] at h1
    linarith
  have hbath : ∀ k : Fin (n + 1), k ≠ 0 → x T k = 0 := by
    intro k hk
    have hkmem : k ∈ Finset.univ.erase 0 := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (‖x T k‖))).mp hzT k hkmem
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  by_cases h00 : x 0 0 = 0
  · refine ⟨0, ?_⟩
    have hT0 : x T 0 = 0 := by
      have : ‖x T 0‖ ^ 2 = 0 := by rw [hback, h00]; simp
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    refine PiLp.ext fun k => ?_
    rw [PiLp.smul_apply, smul_eq_mul]
    by_cases hk : k = 0
    · subst hk
      rw [hT0, h00]
      simp
    · rw [hbath k hk, hempty k hk, mul_zero]
  · have hn : ‖x T 0‖ = ‖x 0 0‖ := by
      nlinarith [norm_nonneg (x T 0), norm_nonneg (x 0 0)]
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Complex.exp (θ * Complex.I) = x T 0 / x 0 0 :=
      (Complex.norm_eq_one_iff _).mp (by
        rw [Complex.norm_div, hn, div_self (norm_ne_zero_iff.mpr h00)])
    refine ⟨-θ, ?_⟩
    have hexp : Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ)) = Complex.exp (θ * Complex.I) := by
      congr 1
      push_cast
      ring
    rw [hexp, hθ]
    refine PiLp.ext fun k => ?_
    rw [PiLp.smul_apply, smul_eq_mul]
    by_cases hk : k = 0
    · subst hk
      exact (div_mul_cancel₀ (x T 0) h00).symm
    · rw [hbath k hk, hempty k hk, mul_zero]

/-- **Exact return puts every mode present in the initial state back in phase.** If the whole
state is back at time `T` up to a phase, then every eigenmode carrying weight at `t = 0` has
turned through a whole number of its own periods. -/
theorem exact_return_lattice (hH : Matrix.IsHermitian H) {x : ℝ → BathState n}
    (hx : IsBathSolution H x) {T θ : ℝ}
    (hret : x T = Complex.exp (-Complex.I * ((θ : ℝ) : ℂ)) • x 0) {j : Fin (n + 1)}
    (hj : (Matrix.IsHermitian.eigenvectorBasis hH).repr (x 0) j ≠ 0) :
    Complex.exp ((-Complex.I * Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j)) *
      (T : ℂ)) = Complex.exp (-Complex.I * ((θ : ℝ) : ℂ)) := by
  rw [IsBathSolution.eq_bathFlow hH hx] at hret
  have h := congrArg (fun y : BathState n => (Matrix.IsHermitian.eigenvectorBasis hH).repr y j) hret
  rw [map_smul, bathFlow_zero hH, repr_bathFlow hH (x 0) T j] at h
  exact mul_right_cancel₀ hj h

/-- **Exact return times are multiples of the relative period `2π/Δω`.** If the initial state
carries weight on two eigenmodes whose eigenvalues differ by `Δω ≠ 0`, then no return of the
whole state (up to a phase) happens except at `T = m · 2π/Δω` for an integer `m`. -/
theorem return_time_multiple (hH : Matrix.IsHermitian H) {x : ℝ → BathState n}
    (hx : IsBathSolution H x) {T θ : ℝ}
    (hret : x T = Complex.exp (-Complex.I * ((θ : ℝ) : ℂ)) • x 0)
    {j l : Fin (n + 1)} (hj : (Matrix.IsHermitian.eigenvectorBasis hH).repr (x 0) j ≠ 0)
    (hl : (Matrix.IsHermitian.eigenvectorBasis hH).repr (x 0) l ≠ 0) {Δω : ℝ} (hΔ : Δω ≠ 0)
    (hjl : Matrix.IsHermitian.eigenvalues hH j - Matrix.IsHermitian.eigenvalues hH l = Δω) :
    ∃ m : ℤ, T = (m : ℝ) * (2 * Real.pi / Δω) := by
  classical
  have h1 := exact_return_lattice hH hx hret hj
  have h2 := exact_return_lattice hH hx hret hl
  rw [← h2] at h1
  have hexp : -Complex.I * (((Matrix.IsHermitian.eigenvalues hH j :
      ℝ) - Matrix.IsHermitian.eigenvalues hH l : ℝ) : ℂ) * (T : ℂ) =
      (-Complex.I * Complex.ofReal (Matrix.IsHermitian.eigenvalues hH j) * (T : ℂ)) -
        (-Complex.I * Complex.ofReal (Matrix.IsHermitian.eigenvalues hH l) * (T : ℂ)) := by
    push_cast
    ring
  have h3 : Complex.exp (-Complex.I * (((Matrix.IsHermitian.eigenvalues hH j :
      ℝ) - Matrix.IsHermitian.eigenvalues hH l : ℝ) : ℂ) * (T : ℂ)) = 1 := by
    rw [hexp, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h3
  refine ⟨-m, ?_⟩
  -- Multiply by `i`: the relative phase condition reads `Δω · T = -m · 2π`.
  have h := congrArg (fun z : ℂ => Complex.I * z) hm
  rw [hjl] at h
  push_cast at h
  ring_nf at h
  rw [Complex.I_sq] at h
  have key : (((Δω * T : ℝ) : ℝ) : ℂ) =
      ((((-m : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    linear_combination h
  have hreal := Complex.ofReal_inj.mp key
  field_simp [hΔ]
  linear_combination hreal

/-- **Target 5. Returnable in principle, at a time that grows with depth.** If the shadow's
energy is entirely back at time `T > 0` and the initial state carries weight on two eigenmodes
`Δω` apart, then `T ≥ 2π/Δω`: no exact return before the recurrence time. Nothing here says the
shadow gets its energy back in any physical time; `Δω → 0` pushes the earliest return to
infinity (`return_time_exceeds_any_bound`). -/
theorem return_time_grows_with_depth (hH : Matrix.IsHermitian H) {x : ℝ → BathState n}
    (hx : IsBathSolution H x) {T : ℝ} (hT : 0 < T)
    (hempty : ∀ k : Fin (n + 1), k ≠ 0 → x 0 k = 0)
    (hback : ‖x T 0‖ ^ 2 = ‖x 0 0‖ ^ 2)
    {j l : Fin (n + 1)} (hj : (Matrix.IsHermitian.eigenvectorBasis hH).repr (x 0) j ≠ 0)
    (hl : (Matrix.IsHermitian.eigenvectorBasis hH).repr (x 0) l ≠ 0) {Δω : ℝ} (hΔ : 0 < Δω)
    (hjl : Matrix.IsHermitian.eigenvalues hH j - Matrix.IsHermitian.eigenvalues hH l = Δω) :
    2 * Real.pi / Δω ≤ T := by
  obtain ⟨θ, hret⟩ := shadow_regain_is_return hH hx hempty hback
  obtain ⟨m, hm⟩ := return_time_multiple hH hx hret hj hl hΔ.ne' hjl
  have hpi : 0 < 2 * Real.pi / Δω := div_pos (by linarith [Real.pi_pos]) hΔ
  have hm0 : 0 < m := by
    by_contra hcon
    push_neg at hcon
    have : T ≤ 0 := by
      rw [hm]
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hcon) hpi.le
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show 1 ≤ m by omega)
  have h1 := mul_le_mul_of_nonneg_left hm1 hpi.le
  rw [mul_one] at h1
  nlinarith

/-- **The return time is unbounded as the bath is made finer.** For every natural bound `B`, if the
hidden part carries two modes no further apart than `2π/(B+1)`, no exact return of the shadow's
energy happens before `T > B`. -/
theorem return_time_exceeds_any_bound (hH : Matrix.IsHermitian H) {x : ℝ → BathState n}
    (hx : IsBathSolution H x) (B : ℕ) {T : ℝ} (hT : 0 < T)
    (hempty : ∀ k : Fin (n + 1), k ≠ 0 → x 0 k = 0)
    (hback : ‖x T 0‖ ^ 2 = ‖x 0 0‖ ^ 2)
    {j l : Fin (n + 1)} (hj : (Matrix.IsHermitian.eigenvectorBasis hH).repr (x 0) j ≠ 0)
    (hl : (Matrix.IsHermitian.eigenvectorBasis hH).repr (x 0) l ≠ 0) {Δω : ℝ} (hΔ : 0 < Δω)
    (hsmall : Δω ≤ 2 * Real.pi / ((B : ℝ) + 1))
    (hjl : Matrix.IsHermitian.eigenvalues hH j - Matrix.IsHermitian.eigenvalues hH l = Δω) :
    (B : ℝ) < T := by
  have hmain := return_time_grows_with_depth hH hx hT hempty hback hj hl hΔ hjl
  have hB : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  have hle : ((B : ℝ) + 1) * Δω ≤ 2 * Real.pi := by
    have := (le_div_iff₀ hB).mp hsmall
    nlinarith
  have : ((B : ℝ) + 1) ≤ 2 * Real.pi / Δω := (le_div_iff₀ hΔ).mpr (by nlinarith)
  linarith

#print axioms shadow_regain_is_return
#print axioms exact_return_lattice
#print axioms return_time_multiple
#print axioms return_time_grows_with_depth
#print axioms return_time_exceeds_any_bound

end Return

end Unification.BathLeak
