import Unification.OscillatorNavierStokes.GalerkinWhole
import Unification.OscillatorNavierStokes.MarkovLimit

/-!
# Viscosity as the Markov limit of a conservative bath

The resolved Fourier modes of the Galerkin whole obey an exact generalized Langevin equation
(`GalerkinWhole.galerkin_generalized_langevin`). Here the bath attached to wavevector `k` is given
the coupling density `γₖ = ν |k|²`: a flat band of density `γₖ/π`, reached as the limit of Gaussian
bands. The resolved frequencies are set to `0` and the bath starts empty, so there is no noise.

## What is proved

* `galerkin_memoryKernel_riemann`: if the couplings of a finite bath are `|cₖⱼ|² = J(Ωₖⱼ) Δ`, its
  memory kernel is the Riemann sum `Σⱼ J(Ωₖⱼ) Δ e^{-iΩₖⱼ τ}` of the continuum kernel. The flat
  density `J = γ/π` gives the Wigner–Weisskopf couplings `|c|² = γ Δ / π`.
* `viscous_markov_limit`: the memory term of the Gaussian band of wavevector `k` tends to
  `ν |k|² ûₖ(t)` along every continuous resolved path.
* `navier_stokes_markov_limit`: **the vector field of the resolved law,
  `navierQuad(û, û)ₖ - ∫₀ᵗ Kₖ(t-s) ûₖ(s) ds`, tends to the Galerkin Navier–Stokes vector field
  `navierQuad(û, û)ₖ - ν |k|² ûₖ` (`Triads.navierQuad`, `Triads.viscousTerm`) at every `t > 0`.**
* `galerkin_whole_markov_limit`: the same along the exact memory terms of finite Galerkin wholes
  whose kernels approximate the Gaussian bands (`ViscousBathFamily`): first the finite baths become
  dense, then the band becomes flat.
* `markov_bath_gain`, `viscous_power_eq`, `bath_gain_eq_viscous_loss`: in the Markov limit the bath
  gains energy at the rate `2 ν Σₖ |k|² |ûₖ|²`, which is exactly the rate at which the viscous term
  removes energy from the resolved modes. `navier_stokes_energy_rate`: on solenoidal real fields that
  is the whole energy loss of Galerkin Navier–Stokes, because the triad term does no work.

## What is assumed and not proved

* `γₖ = ν |k|²` is taken here as the coupling density. `RelationalViscosity` derives it, as the
  scaling limit of the rate of registration channels that read only velocity differences,
  isotropically (`RelationalViscosity.relational_viscosity`). Any other density `γₖ` gives the
  theorems of this file with `ν |k|²` replaced by `γₖ` (`RelationalViscosity.rate_markov_limit`).
* `ViscousBathFamily` is a hypothesis: uniform convergence of the finite-bath kernels to the
  Gaussian-band kernel (see `MarkovLimit.DenseBathLimit`).
* The limits are limits of the vector field along a fixed continuous path. Convergence of the
  solutions of the whole to the solution of Galerkin Navier–Stokes, which needs a Grönwall estimate
  for the nonlinear memory equation, is not proved.
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex Filter Unification.Triads
open scoped Topology ComplexConjugate

variable {T : Truncation}

/-- The bath coupling density of wavevector `k`: `γₖ = ν |k|²`. Derived in `RelationalViscosity`
as the scaling limit of the relational registration rate. -/
def viscousRate (ν : ℝ) (k : T.K) : ℝ := ν * (waveNormSq k.1 : ℝ)

/-- The memory term of resolved coordinate `p = (k, a)` for the Gaussian band of width `L` and
coupling density `ν |k|²`. -/
def bandMemory (ν L : ℝ) (u : ℝ → Coord T → ℂ) (p : Coord T) (t : ℝ) : ℂ :=
  kernelAction (continuumKernel (gaussianDensity (viscousRate ν p.1) L)) (fun s => u s p) t

/-- A finite bath with couplings `|cₖⱼ|² = J(Ωₖⱼ) Δ` has as memory kernel the Riemann sum of the
continuum kernel of the spectral density `J`. -/
theorem galerkin_memoryKernel_riemann {J : Type*} [Fintype J] (ω : T.K → ℝ) (Ω : T.K → J → ℝ)
    (c : T.K → J → ℂ) (D : ℝ → ℝ) (Δ : ℝ) (hc : ∀ k j, normSq (c k j) = D (Ω k j) * Δ)
    (k : T.K) (a : Fin 3) (τ : ℝ) :
    memoryKernel (galerkinWhole T ω Ω c) (k, a) τ =
      ∑ j, ((D (Ω k j) * Δ : ℝ) : ℂ) * rot (Ω k j) τ := by
  rw [galerkin_memoryKernel]
  simp_rw [hc]

/-- **Viscous damping as a Markov limit.** Along every continuous resolved path, the memory term of
the Gaussian band of coupling density `ν |k|²` tends to `ν |k|² ûₖ(t)` as the band becomes flat. -/
theorem viscous_markov_limit (ν : ℝ) {u : ℝ → Coord T → ℂ} (hu : ∀ p, Continuous fun s => u s p)
    (p : Coord T) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L => bandMemory ν L u p t) atTop (𝓝 ((viscousRate ν p.1 : ℂ) * u t p)) :=
  gaussian_markov_limit _ (hu p) ht

theorem viscousTerm_apply (ν : ℝ) (U : ModeField T) (k : T.K) (a : Fin 3) :
    viscousTerm T ν U k a = -((viscousRate ν k : ℂ) * U k a) := by
  simp only [viscousTerm, viscousRate, Pi.smul_apply, Complex.real_smul]
  push_cast
  ring

/-- **Galerkin Navier–Stokes is the Markov limit of the resolved law.** Along every continuous
resolved path `û` and at every time `t > 0`, the vector field `navierQuad(û, û)ₖ - ∫₀ᵗ Kₖ(t-s) ûₖ(s) ds`
of the resolved law with an empty bath, zero resolved frequencies and Gaussian bands of coupling
density `ν |k|²`, tends to the Galerkin Navier–Stokes vector field
`navierQuad(û, û)ₖ - ν |k|² ûₖ` as the bands become flat. -/
theorem navier_stokes_markov_limit (ν : ℝ) {u : ℝ → Coord T → ℂ}
    (hu : ∀ p, Continuous fun s => u s p) (k : T.K) (a : Fin 3) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L => navierQuad T (toField T (u t)) (toField T (u t)) k a - bandMemory ν L u (k, a) t)
      atTop (𝓝 ((navierQuad T (toField T (u t)) (toField T (u t)) k +
        viscousTerm T ν (toField T (u t)) k) a)) := by
  have h := (viscous_markov_limit ν hu (k, a) ht).const_sub
    (navierQuad T (toField T (u t)) (toField T (u t)) k a)
  rw [Pi.add_apply, viscousTerm_apply, ← sub_eq_add_neg]
  exact h

/-- Finite Galerkin baths, indexed by a width `L` and a refinement `n`, whose kernels converge
uniformly on `[0, t]`, for every `L > 0` and every wavevector, to the kernel of the Gaussian band of
coupling density `ν |k|²`. A hypothesis about the chosen baths. -/
structure ViscousBathFamily (ν t : ℝ) {J : ℕ → Type*} [∀ n, Fintype (J n)]
    (Ω : ℝ → (n : ℕ) → T.K → J n → ℝ) (c : ℝ → (n : ℕ) → T.K → J n → ℂ) : Prop where
  /-- Dense-bath convergence of the kernels. -/
  dense : ∀ L, 0 < L → ∀ k : T.K,
    DenseBathLimit (fun n τ => ∑ j, (normSq (c L n k j) : ℂ) * rot (Ω L n k j) τ)
      (continuumKernel (gaussianDensity (viscousRate ν k) L)) t

/-- **The exact memory of finite Galerkin wholes has viscous damping as its iterated limit.** For
finite baths approximating the Gaussian bands, the exact memory term of the Galerkin whole
converges, as the baths become dense, to the band memory; and the band memory converges, as the
band becomes flat, to `ν |k|² ûₖ(t)`. -/
theorem galerkin_whole_markov_limit (ν : ℝ) {t : ℝ} (ht : 0 < t) {J : ℕ → Type*}
    [∀ n, Fintype (J n)] {Ω : ℝ → (n : ℕ) → T.K → J n → ℝ} {c : ℝ → (n : ℕ) → T.K → J n → ℂ}
    (hB : ViscousBathFamily ν t Ω c) (ω : T.K → ℝ) {u : ℝ → Coord T → ℂ}
    (hu : ∀ p, Continuous fun s => u s p) (k : T.K) (a : Fin 3) :
    (∀ L, 0 < L → Tendsto (fun n => memory (galerkinWhole T ω (Ω L n) (c L n)) u (k, a) t) atTop
      (𝓝 (bandMemory ν L u (k, a) t))) ∧
    Tendsto (fun L => bandMemory ν L u (k, a) t) atTop
      (𝓝 ((viscousRate ν k : ℂ) * u t (k, a))) :=
  ⟨fun L hL => (hB.dense L hL k).tendsto_kernelAction ht.le (hu (k, a)),
    viscous_markov_limit ν hu (k, a) ht⟩

/-! ## Energy: viscous loss equals bath gain -/

/-- Rate `2 Σₖ |k|² ν |ûₖ|²` at which viscosity removes energy from the resolved modes. -/
def viscousLoss (ν : ℝ) (x : Coord T → ℂ) : ℝ := 2 * ∑ p, viscousRate ν p.1 * ‖x p‖ ^ 2

/-- **In the Markov limit the bath gains energy at the viscous rate.** With an empty bath the exact
rate at which the bath gains energy is `2 Σ Re(conj ûₚ · memoryₚ)` (`galerkin_bath_gain`); for the
band memory it tends to `2 ν Σₖ |k|² |ûₖ(t)|²`. -/
theorem markov_bath_gain (ν : ℝ) {u : ℝ → Coord T → ℂ} (hu : ∀ p, Continuous fun s => u s p)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L => 2 * ∑ p, (conj (u t p) * bandMemory ν L u p t).re) atTop
      (𝓝 (viscousLoss ν (u t))) := by
  rw [viscousLoss]
  refine Tendsto.const_mul 2 (tendsto_finsetSum _ fun p _ => ?_)
  have h := ((viscous_markov_limit ν hu p ht).const_mul (conj (u t p)))
  have hre := (Complex.continuous_re.tendsto _).comp h
  have e : (conj (u t p) * ((viscousRate ν p.1 : ℂ) * u t p)).re =
      viscousRate ν p.1 * ‖u t p‖ ^ 2 := by
    rw [mul_left_comm, Complex.re_ofReal_mul, mul_comm (conj _), Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← e]
  exact hre

/-- The viscous term removes energy at exactly the rate `viscousLoss`. -/
theorem viscous_power_eq (ν : ℝ) (x : Coord T → ℂ) :
    2 * ∑ p, (conj (x p) * viscousTerm T ν (toField T x) p.1 p.2).re = -viscousLoss ν x := by
  rw [viscousLoss, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [viscousTerm_apply, mul_neg, Complex.neg_re, mul_left_comm, Complex.re_ofReal_mul,
    show toField T x p.1 p.2 = x p from rfl, mul_comm (conj _), Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **Energy lost to viscosity equals energy gained by the bath.** In the Markov limit the bath gains
energy at the rate `viscousLoss`, which is the negative of the power of the viscous term on the
resolved modes. -/
theorem bath_gain_eq_viscous_loss (ν : ℝ) {u : ℝ → Coord T → ℂ}
    (hu : ∀ p, Continuous fun s => u s p) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L => 2 * ∑ p, (conj (u t p) * bandMemory ν L u p t).re) atTop
      (𝓝 (-(2 * ∑ p, (conj (u t p) * viscousTerm T ν (toField T (u t)) p.1 p.2).re))) := by
  rw [viscous_power_eq, neg_neg]
  exact markov_bath_gain ν hu ht

/-- On a solenoidal real field the Galerkin Navier–Stokes vector field changes the energy
`Σ |ûₖ|²` at the rate `-viscousLoss`: the triad term does no work, so all loss is viscous. -/
theorem navier_stokes_energy_rate (ν : ℝ) {x : Coord T → ℂ} (hI : IsIncomp T (toField T x))
    (hR : IsReal T (toField T x)) :
    2 * ∑ p, (conj (x p) * (navierQuad T (toField T x) (toField T x) p.1 +
      viscousTerm T ν (toField T x) p.1) p.2).re = -viscousLoss ν x := by
  have h0 := galerkin_power_eq_zero (J := Empty) (fun _ => 0) (fun _ e => e.elim)
    (fun _ e => e.elim) hI hR
  rw [← viscous_power_eq]
  simp only [Pi.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib, mul_add]
  rw [show ∑ p, (conj (x p) * navierQuad T (toField T x) (toField T x) p.1 p.2).re = 0 from h0,
    mul_zero, zero_add]

#print axioms galerkin_memoryKernel_riemann
#print axioms viscous_markov_limit
#print axioms viscousTerm_apply
#print axioms navier_stokes_markov_limit
#print axioms galerkin_whole_markov_limit
#print axioms markov_bath_gain
#print axioms viscous_power_eq
#print axioms bath_gain_eq_viscous_loss
#print axioms navier_stokes_energy_rate

end Unification.OscillatorNavierStokes
