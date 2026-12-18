import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact elimination of a linear oscillator bath (Mori–Zwanzig, Caldeira–Leggett)

A finite resolved shadow `u : ι → ℂ` with an arbitrary nonlinear self-interaction `F` is coupled
linearly to a finite bath. Every shadow coordinate `k` has its own bath oscillators
`b k j` (`j : J`), with frequencies `Ω k j` and complex couplings `c k j`:

    u̇ₖ   = -i ωₖ uₖ + Fₖ(u) - i Σⱼ cₖⱼ bₖⱼ,
    ḃₖⱼ  = -i Ωₖⱼ bₖⱼ - i conj(cₖⱼ) uₖ.

The linear part is Hermitian, so it exchanges energy between shadow and bath without creating or
destroying any (`IsWholeSolution`). This is the conservative whole.

## What is proved

* `bath_variation_of_constants`: each bath amplitude is exactly its free rotation plus the
  rotated history of the shadow coordinate it is coupled to,
  `bₖⱼ(t) = e^{-iΩₖⱼ t} bₖⱼ(0) - i conj(cₖⱼ) ∫₀ᵗ e^{-iΩₖⱼ (t-s)} uₖ(s) ds`.
* `generalized_langevin`: substituting this into the shadow law gives, exactly and with no
  approximation, the generalized Langevin equation
  `u̇ₖ = -i ωₖ uₖ + Fₖ(u) - ∫₀ᵗ Kₖ(t-s) uₖ(s) ds + ηₖ(t)`, with memory kernel
  `Kₖ(τ) = Σⱼ |cₖⱼ|² e^{-iΩₖⱼ τ}` (`memoryKernel`) and noise `ηₖ` (`noise`) fixed by the initial
  bath state.
* `noise_of_empty_bath`, `generalized_langevin_empty_bath`: an initially empty bath gives
  `η = 0`, so the shadow obeys a closed, deterministic, history-dependent law.
* `total_energy_hasDerivAt`: the total energy `Σₖ |uₖ|² + Σₖⱼ |bₖⱼ|²` has time derivative
  `2 Σₖ Re(conj uₖ · Fₖ(u))`, the power of the nonlinear term alone.
* `total_energy_conserved`: if `F` does no work along the trajectory, the total energy is
  exactly constant.
* `shadow_energy_hasDerivAt`, `bath_energy_hasDerivAt`, `bath_gain_eq_shadow_exchange`: the
  coupling moves energy from shadow to bath at the rate `exchangeRate` and from bath to shadow
  at the opposite rate; written through the generalized Langevin equation, the bath gains
  exactly `2 Σₖ Re(conj uₖ · (∫₀ᵗ Kₖ(t-s) uₖ(s) ds - ηₖ(t)))`.

## What is not proved here

Existence of a solution of the whole is not used: every statement is about any solution. The
nonlinear term is arbitrary here; `GalerkinWhole` specialises it to the triad advection. The
passage to a Markovian, viscous law is in `MarkovLimit` and `Viscosity`.

## Bridges

Zwanzig, J. Stat. Phys. 9, 215 (1973), doi 10.1007/BF01008729 (nonlinear generalized Langevin
equations from an oscillator bath); Caldeira and Leggett, Ann. Phys. 149, 374 (1983),
doi 10.1016/0003-4916(83)90202-6; Ford, Kac and Mazur, J. Math. Phys. 6, 504 (1965),
doi 10.1063/1.1704304.
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex MeasureTheory intervalIntegral
open scoped ComplexConjugate InnerProductSpace

/-- The data of a conservative whole: a finite shadow `ι` with frequencies `ω`, a bath of
oscillators `J` for every shadow coordinate with frequencies `Ω` and couplings `c`, and a
nonlinear self-interaction `F` of the shadow. -/
structure Whole (ι J : Type*) where
  /-- Shadow frequencies. -/
  ω : ι → ℝ
  /-- Bath frequencies: oscillator `j` of the bath attached to shadow coordinate `k`. -/
  Ω : ι → J → ℝ
  /-- Couplings between shadow coordinate `k` and its bath oscillator `j`. -/
  c : ι → J → ℂ
  /-- Nonlinear self-interaction of the shadow. -/
  F : (ι → ℂ) → (ι → ℂ)

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- `(u, b)` solves the coupled law of the whole `W` at every time. -/
structure IsWholeSolution (W : Whole ι J) (u : ℝ → ι → ℂ) (b : ℝ → ι → J → ℂ) : Prop where
  /-- The shadow law. -/
  shadow : ∀ t k, HasDerivAt (fun s => u s k)
    (-I * (W.ω k : ℂ) * u t k + W.F (u t) k - I * ∑ j, W.c k j * b t k j) t
  /-- The bath law. -/
  bath : ∀ t k j, HasDerivAt (fun s => b s k j)
    (-I * (W.Ω k j : ℂ) * b t k j - I * conj (W.c k j) * u t k) t

/-- The phase `e^{-iΩτ}` of a free oscillator of frequency `Ω` after time `τ`. -/
def rot (Ω τ : ℝ) : ℂ := exp (-I * (Ω : ℂ) * (τ : ℂ))

/-- The memory kernel of shadow coordinate `k`: `Kₖ(τ) = Σⱼ |cₖⱼ|² e^{-iΩₖⱼ τ}`. -/
def memoryKernel (W : Whole ι J) (k : ι) (τ : ℝ) : ℂ :=
  ∑ j, (normSq (W.c k j) : ℂ) * rot (W.Ω k j) τ

/-- The memory term `∫₀ᵗ Kₖ(t-s) uₖ(s) ds` of a shadow path `u`. -/
def memory (W : Whole ι J) (u : ℝ → ι → ℂ) (k : ι) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, memoryKernel W k (t - s) * u s k

/-- The noise `ηₖ(t) = -i Σⱼ cₖⱼ e^{-iΩₖⱼ t} bₖⱼ(0)` fixed by the initial bath state `b₀`. -/
def noise (W : Whole ι J) (b₀ : ι → J → ℂ) (k : ι) (t : ℝ) : ℂ :=
  -I * ∑ j, W.c k j * rot (W.Ω k j) t * b₀ k j

theorem rot_zero (Ω : ℝ) : rot Ω 0 = 1 := by simp [rot]

theorem rot_mul_rot_neg (Ω t s : ℝ) : rot Ω t * rot Ω (-s) = rot Ω (t - s) := by
  simp only [rot, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_rot (Ω τ : ℝ) : ‖rot Ω τ‖ = 1 := by
  rw [rot, Complex.norm_exp]
  simp

theorem continuous_rot (Ω : ℝ) : Continuous (rot Ω) := by
  unfold rot
  fun_prop

theorem hasDerivAt_rot (Ω τ : ℝ) : HasDerivAt (rot Ω) (rot Ω τ * (-I * (Ω : ℂ))) τ := by
  have h : HasDerivAt (fun τ : ℝ => -I * (Ω : ℂ) * (τ : ℂ)) (-I * (Ω : ℂ)) τ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (-I * (Ω : ℂ))
  exact h.cexp

omit [Fintype ι] in
/-- The empty bath gives no noise. -/
theorem noise_of_empty_bath (W : Whole ι J) (k : ι) (t : ℝ) : noise W 0 k t = 0 := by
  simp [noise]

omit [Fintype ι] in
theorem IsWholeSolution.continuous_shadow {W : Whole ι J} {u : ℝ → ι → ℂ}
    {b : ℝ → ι → J → ℂ} (h : IsWholeSolution W u b) (k : ι) : Continuous fun s => u s k :=
  continuous_iff_continuousAt.2 fun t => (h.shadow t k).continuousAt

omit [Fintype ι] in
/-- **Variation of constants for the bath.** Each bath amplitude is its free rotation plus the
rotated history of the shadow coordinate it is coupled to. -/
theorem bath_variation_of_constants {W : Whole ι J} {u : ℝ → ι → ℂ} {b : ℝ → ι → J → ℂ}
    (h : IsWholeSolution W u b) (k : ι) (j : J) (t : ℝ) :
    b t k j = rot (W.Ω k j) t * b 0 k j -
      I * conj (W.c k j) * ∫ s in (0 : ℝ)..t, rot (W.Ω k j) (t - s) * u s k := by
  set Ω := W.Ω k j
  set c := W.c k j
  -- `φ(s) = e^{iΩs} b(s)` only feels the source term.
  have hφ : ∀ s, HasDerivAt (fun s => rot Ω (-s) * b s k j)
      (-I * conj c * (rot Ω (-s) * u s k)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => rot Ω (-s)) (-(rot Ω (-s) * (-I * (Ω : ℂ)))) s := by
      have := (hasDerivAt_rot Ω (-s)).scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using this
    refine (h1.mul (h.bath s k j)).congr_deriv ?_
    ring
  have hcont : Continuous fun s => -I * conj c * (rot Ω (-s) * u s k) :=
    continuous_const.mul (((continuous_rot Ω).comp continuous_neg).mul (h.continuous_shadow k))
  have hftc := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hφ s)
    (hcont.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [neg_zero, rot_zero, one_mul] at hftc
  have hb : b t k j = rot Ω t * (rot Ω (-t) * b t k j) := by
    rw [← mul_assoc, rot_mul_rot_neg, sub_self, rot_zero, one_mul]
  have hint : rot Ω t * ∫ s in (0 : ℝ)..t, rot Ω (-s) * u s k =
      ∫ s in (0 : ℝ)..t, rot Ω (t - s) * u s k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← mul_assoc, rot_mul_rot_neg]
  rw [hb, ← hint, eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hftc.symm).symm]
  ring

omit [Fintype ι] in
/-- The exchange term `-i Σⱼ cₖⱼ bₖⱼ(t)` equals noise minus memory. -/
theorem exchange_eq_noise_sub_memory {W : Whole ι J} {u : ℝ → ι → ℂ} {b : ℝ → ι → J → ℂ}
    (h : IsWholeSolution W u b) (k : ι) (t : ℝ) :
    -I * ∑ j, W.c k j * b t k j = noise W (b 0) k t - memory W u k t := by
  have hint : ∀ j ∈ (Finset.univ : Finset J), IntervalIntegrable
      (fun s => (normSq (W.c k j) : ℂ) * rot (W.Ω k j) (t - s) * u s k) volume 0 t := by
    intro j _
    refine Continuous.intervalIntegrable ?_ 0 t
    exact (continuous_const.mul ((continuous_rot _).comp (continuous_const.sub continuous_id))).mul
      (h.continuous_shadow k)
  have hmem : memory W u k t =
      ∑ j, (normSq (W.c k j) : ℂ) * ∫ s in (0 : ℝ)..t, rot (W.Ω k j) (t - s) * u s k := by
    rw [memory]
    have : (fun s => memoryKernel W k (t - s) * u s k) =
        fun s => ∑ j, (normSq (W.c k j) : ℂ) * rot (W.Ω k j) (t - s) * u s k := by
      funext s
      rw [memoryKernel, Finset.sum_mul]
    rw [this, intervalIntegral.integral_finsetSum hint]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  rw [hmem, noise]
  simp_rw [bath_variation_of_constants h k _ t]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : W.c k j * conj (W.c k j) = (normSq (W.c k j) : ℂ) := Complex.mul_conj _
  linear_combination (-1 : ℂ) * (∫ s in (0 : ℝ)..t, rot (W.Ω k j) (t - s) * u s k) * hc +
    (W.c k j * conj (W.c k j) * ∫ s in (0 : ℝ)..t, rot (W.Ω k j) (t - s) * u s k) * Complex.I_sq

omit [Fintype ι] in
/-- **The generalized Langevin equation, exactly.** Along any solution of the whole, each shadow
coordinate obeys `u̇ₖ = -i ωₖ uₖ + Fₖ(u) - ∫₀ᵗ Kₖ(t-s) uₖ(s) ds + ηₖ(t)`, with the memory kernel
`Kₖ(τ) = Σⱼ |cₖⱼ|² e^{-iΩₖⱼ τ}` and the noise `ηₖ` fixed by the initial bath state. -/
theorem generalized_langevin {W : Whole ι J} {u : ℝ → ι → ℂ} {b : ℝ → ι → J → ℂ}
    (h : IsWholeSolution W u b) (k : ι) (t : ℝ) :
    HasDerivAt (fun s => u s k)
      (-I * (W.ω k : ℂ) * u t k + W.F (u t) k - memory W u k t + noise W (b 0) k t) t := by
  refine (h.shadow t k).congr_deriv ?_
  rw [sub_eq_add_neg _ (I * _), ← neg_mul, exchange_eq_noise_sub_memory h k t]
  ring

omit [Fintype ι] in
/-- With the bath initially empty the noise vanishes, and the shadow obeys a closed
history-dependent law `u̇ₖ = -i ωₖ uₖ + Fₖ(u) - ∫₀ᵗ Kₖ(t-s) uₖ(s) ds`. -/
theorem generalized_langevin_empty_bath {W : Whole ι J} {u : ℝ → ι → ℂ}
    {b : ℝ → ι → J → ℂ} (h : IsWholeSolution W u b) (h0 : b 0 = 0) (k : ι) (t : ℝ) :
    HasDerivAt (fun s => u s k)
      (-I * (W.ω k : ℂ) * u t k + W.F (u t) k - memory W u k t) t := by
  have := generalized_langevin h k t
  rwa [h0, noise_of_empty_bath, add_zero] at this

/-! ## Energy -/

/-- Energy `Σₖ |uₖ|²` of the shadow. -/
def shadowEnergy (x : ι → ℂ) : ℝ := ∑ k, ‖x k‖ ^ 2

/-- Energy `Σₖⱼ |bₖⱼ|²` of the bath. -/
def bathEnergy (y : ι → J → ℂ) : ℝ := ∑ k, ∑ j, ‖y k j‖ ^ 2

/-- The power `Σₖ Re(conj uₖ · Fₖ(u))` delivered by the nonlinear term. -/
def power (W : Whole ι J) (x : ι → ℂ) : ℝ := ∑ k, (conj (x k) * W.F x k).re

/-- The rate `Σₖ Re(conj uₖ · (-i Σⱼ cₖⱼ bₖⱼ))` at which the bath pushes energy into the shadow. -/
def exchangeRate (W : Whole ι J) (x : ι → ℂ) (y : ι → J → ℂ) : ℝ :=
  ∑ k, (conj (x k) * (-I * ∑ j, W.c k j * y k j)).re

theorem hasDerivAt_normSq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (conj (f t) * f').re) t := by
  have h := hf.norm_sq
  rw [Complex.inner, mul_comm f'] at h
  exact h

private theorem shadow_step (z F X : ℂ) (r : ℝ) :
    2 * (conj z * (-I * (r : ℂ) * z + F - I * X)).re =
      2 * (conj z * F).re + 2 * (conj z * (-I * X)).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private theorem bath_step (u b c : ℂ) (r : ℝ) :
    2 * (conj b * (-I * (r : ℂ) * b - I * conj c * u)).re = -(2 * (conj u * (-I * (c * b))).re) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- The shadow energy changes by the work of `F` plus the exchange with the bath. -/
theorem shadow_energy_hasDerivAt {W : Whole ι J} {u : ℝ → ι → ℂ} {b : ℝ → ι → J → ℂ}
    (h : IsWholeSolution W u b) (t : ℝ) :
    HasDerivAt (fun s => shadowEnergy (u s))
      (2 * power W (u t) + 2 * exchangeRate W (u t) (b t)) t := by
  unfold shadowEnergy
  refine (HasDerivAt.fun_sum fun k _ => hasDerivAt_normSq_complex (h.shadow t k)).congr_deriv ?_
  rw [Finset.sum_congr rfl fun k _ => shadow_step (u t k) (W.F (u t) k)
    (∑ j, W.c k j * b t k j) (W.ω k), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

/-- The bath energy changes by the opposite of the exchange. -/
theorem bath_energy_hasDerivAt {W : Whole ι J} {u : ℝ → ι → ℂ} {b : ℝ → ι → J → ℂ}
    (h : IsWholeSolution W u b) (t : ℝ) :
    HasDerivAt (fun s => bathEnergy (b s)) (-(2 * exchangeRate W (u t) (b t))) t := by
  unfold bathEnergy
  refine (HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun j _ =>
    hasDerivAt_normSq_complex (h.bath t k j)).congr_deriv ?_
  rw [exchangeRate, Finset.mul_sum _ _ (2 : ℝ), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun j _ => bath_step (u t k) (b t k j) (W.c k j) (W.Ω k j),
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-- **Exact energy balance of the whole.** The total energy of shadow and bath changes only by the
work of the nonlinear term: the linear coupling exchanges energy and creates none. -/
theorem total_energy_hasDerivAt {W : Whole ι J} {u : ℝ → ι → ℂ} {b : ℝ → ι → J → ℂ}
    (h : IsWholeSolution W u b) (t : ℝ) :
    HasDerivAt (fun s => shadowEnergy (u s) + bathEnergy (b s)) (2 * power W (u t)) t := by
  refine ((shadow_energy_hasDerivAt h t).add (bath_energy_hasDerivAt h t)).congr_deriv ?_
  ring

/-- **Conservation of the whole.** If the nonlinear term does no work along the trajectory, the
total energy `Σₖ |uₖ|² + Σₖⱼ |bₖⱼ|²` is exactly constant. -/
theorem total_energy_conserved {W : Whole ι J} {u : ℝ → ι → ℂ} {b : ℝ → ι → J → ℂ}
    (h : IsWholeSolution W u b) (hF : ∀ t, power W (u t) = 0) (t : ℝ) :
    shadowEnergy (u t) + bathEnergy (b t) = shadowEnergy (u 0) + bathEnergy (b 0) := by
  have hd : ∀ s, HasDerivAt (fun s => shadowEnergy (u s) + bathEnergy (b s)) 0 s := by
    intro s
    simpa [hF s] using total_energy_hasDerivAt h s
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

/-- **Energy that leaves the shadow arrives in the bath.** Written through the generalized
Langevin equation, the bath energy grows at exactly
`2 Σₖ Re(conj uₖ · (∫₀ᵗ Kₖ(t-s) uₖ(s) ds - ηₖ(t)))`, the work done by the memory and noise
terms on the shadow, with the opposite sign. -/
theorem bath_gain_eq_shadow_exchange {W : Whole ι J} {u : ℝ → ι → ℂ} {b : ℝ → ι → J → ℂ}
    (h : IsWholeSolution W u b) (t : ℝ) :
    HasDerivAt (fun s => bathEnergy (b s))
      (2 * ∑ k, (conj (u t k) * (memory W u k t - noise W (b 0) k t)).re) t := by
  refine (bath_energy_hasDerivAt h t).congr_deriv ?_
  simp only [exchangeRate, exchange_eq_noise_sub_memory h, ← Finset.sum_neg_distrib,
    Finset.mul_sum, ← mul_neg, ← Complex.neg_re, ← mul_neg, neg_sub]

#print axioms bath_variation_of_constants
#print axioms exchange_eq_noise_sub_memory
#print axioms generalized_langevin
#print axioms generalized_langevin_empty_bath
#print axioms shadow_energy_hasDerivAt
#print axioms bath_energy_hasDerivAt
#print axioms total_energy_hasDerivAt
#print axioms total_energy_conserved
#print axioms bath_gain_eq_shadow_exchange

end Unification.OscillatorNavierStokes
