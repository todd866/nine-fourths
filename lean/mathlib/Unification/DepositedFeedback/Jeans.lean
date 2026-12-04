import Unification.Cosmology
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Density–potential feedback in an expanding dust background

Use the subhorizon linear Newtonian equations in comoving Fourier coordinates,
as in D. Tong, *Cosmology*, §3, "Structure Formation". The potential perturbation
is constrained by Poisson's equation at each time. The cut removes its force on
the mode, leaving the background expansion and the initial density and velocity
fixed. All statements about unbounded growth concern the linear transfer factor;
a finite-amplitude physical mode leaves the linear regime as its contrast grows.
-/
namespace Unification.CosmologicalFeedback

open Filter
open scoped Topology

/-- `θ` is velocity divergence divided by the scale factor, `J = 4πGρ`,
and positive `k` is the comoving wavenumber. Evolution takes place at `t > 0`. -/
structure DustMode (a H J : ℝ → ℝ) (k : ℝ) where
  k_pos : 0 < k
  scale_pos : ∀ t, 0 < t → 0 < a t
  scale_rate : ∀ t, 0 < t → HasDerivAt a (H t * a t) t
  contrast : ℝ → ℝ
  divergence : ℝ → ℝ
  potential : ℝ → ℝ
  continuity : ∀ t, 0 < t → HasDerivAt contrast (-divergence t) t
  euler : ∀ t, 0 < t → HasDerivAt divergence
    (k ^ 2 * potential t / (a t) ^ 2 - 2 * H t * divergence t) t
  poisson : ∀ t, 0 < t → -(k ^ 2) * potential t = (a t) ^ 2 * J t * contrast t

/-- Eliminating the potential from Poisson and the two evolution equations gives
the usual linear equation δ'' + 2 H δ' = 4πGρ δ for every nonzero dust mode. -/
theorem DustMode.jeans_growth {a H J : ℝ → ℝ} {k : ℝ} (m : DustMode a H J k)
    {t : ℝ} (ht : 0 < t) :
    deriv (deriv m.contrast) t + 2 * H t * deriv m.contrast t = J t * m.contrast t := by
  have hv : deriv m.contrast =ᶠ[𝓝 t] (fun s => -m.divergence s) :=
    (eventually_gt_nhds ht).mono fun s hs => (m.continuity s hs).deriv
  have hp := m.poisson t ht
  have ha := (m.scale_pos t ht).ne'
  rw [hv.deriv_eq]
  change deriv (-m.divergence) t + _ = _
  rw [(m.euler t ht).neg.deriv, (m.continuity t ht).deriv]
  field_simp [ha]
  linarith

/-- The density determines the potential uniquely at each nonzero wavenumber. -/
theorem DustMode.potential_of_density {a H J : ℝ → ℝ} {k : ℝ} (m : DustMode a H J k)
    {t : ℝ} (ht : 0 < t) :
    m.potential t = -((a t) ^ 2 * J t * m.contrast t) / k ^ 2 := by
  apply (eq_div_iff (pow_ne_zero _ m.k_pos.ne')).2
  linarith [m.poisson t ht]

/-- Contact with the spine's homogeneous background API. The perturbation law
adds the pressureless Euler, continuity and Poisson assumptions above. -/
theorem jeans_on_FLRW {pc : BlackHole.PhysicalConstants} (U : Cosmology.FLRWHistory pc)
    {a : ℝ → ℝ} {k : ℝ} (m : DustMode a U.H (fun t => 4 * Real.pi * pc.G * U.ρ t) k)
    {t : ℝ} (ht : 0 < t) :
    deriv (deriv m.contrast) t + 2 * U.H t * deriv m.contrast t =
      4 * Real.pi * pc.G * U.ρ t * m.contrast t := m.jeans_growth ht

noncomputable def edsScale (t : ℝ) : ℝ := t ^ (2/3 : ℝ)
noncomputable def edsH (t : ℝ) : ℝ := 2 / (3*t)
noncomputable def edsSource (t : ℝ) : ℝ := 2 / (3*t^2)
noncomputable def growing (t : ℝ) : ℝ := t ^ (2/3 : ℝ)
noncomputable def coasting (t : ℝ) : ℝ := 3 - 2 * t ^ (-1/3 : ℝ)

private theorem power_slope {t : ℝ} (ht : 0 < t) (p : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ p / t) t := by
  convert Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht.ne') using 1
  rw [Real.rpow_sub ht, Real.rpow_one]
  ring

/-- Scale factor, Hubble expansion and source belong to the same flat
matter-only (Λ=0) Friedmann background on positive cosmic time. -/
theorem eds_background {t : ℝ} (ht : 0 < t) :
    deriv edsScale t = edsH t * edsScale t ∧ edsSource t = (3/2) * (edsH t)^2 := by
  constructor
  · rw [show deriv edsScale t = (2/3 : ℝ) * t ^ (2/3 : ℝ) / t from
      (power_slope ht (2/3)).deriv]
    unfold edsScale edsH
    ring
  · unfold edsH edsSource
    ring

/-- For the growing mode, the Poisson potential is constant in cosmic time
because a²(4πGρ)δ is constant. -/
theorem growing_poisson_source {t : ℝ} (ht : 0 < t) :
    edsScale t ^ 2 * edsSource t * growing t = 2/3 := by
  have hp : (t ^ (2/3 : ℝ)) ^ 3 = t ^ (2 : ℕ) := by
    calc
      (t ^ (2/3 : ℝ)) ^ 3 = t ^ ((2/3 : ℝ) * (3 : ℕ)) :=
        (Real.rpow_mul_natCast ht.le _ _).symm
      _ = t ^ (2 : ℕ) := by norm_num
  unfold edsScale edsSource growing
  field_simp [ht.ne']
  nlinarith [hp]

/-- Exact Fourier potential for a growing mode with signed initial amplitude ε. -/
theorem growing_potential_constant {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (ε : ℝ) :
    -(k ^ 2) * (-(2*ε) / (3*k^2)) =
      edsScale t ^ 2 * edsSource t * (ε * growing t) := by
  calc
    _ = (2/3 : ℝ) * ε := by field_simp [hk.ne']
    _ = _ := by rw [← growing_poisson_source ht]; ring

/-- Both transfer factors solve a first-order pair giving a second-order
linear growth law. The supplied velocity is the actual time derivative. -/
def Solves (J δ v : ℝ → ℝ) : Prop :=
  ∀ t, 0 < t → HasDerivAt δ (v t) t ∧
    HasDerivAt v (J t * δ t - 2 * edsH t * v t) t

theorem Solves.growth_equation {J δ v : ℝ → ℝ} (h : Solves J δ v) {t : ℝ} (ht : 0 < t) :
    deriv (deriv δ) t + 2 * edsH t * deriv δ t = J t * δ t := by
  have heq : deriv δ =ᶠ[𝓝 t] v :=
    (eventually_gt_nhds ht).mono fun s hs => ((h s hs).1).deriv
  rw [heq.deriv_eq, ((h t ht).2).deriv, ((h t ht).1).deriv]
  ring

private noncomputable def growV (t : ℝ) : ℝ := (2/3 : ℝ) * t ^ (-1/3 : ℝ)
private noncomputable def coastV (t : ℝ) : ℝ := (2/3 : ℝ) * t ^ (-4/3 : ℝ)

private theorem growing_solves : Solves edsSource growing growV := by
  intro t ht
  have h (p : ℝ) := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht.ne')
  constructor
  · change HasDerivAt (fun x : ℝ => x ^ (2/3 : ℝ)) ((2/3 : ℝ) * t ^ (-1/3 : ℝ)) t
    simpa only [show (2/3 : ℝ) - 1 = -1/3 by norm_num] using h (2/3)
  · have hv := (power_slope ht (-1/3)).const_mul (2/3 : ℝ)
    convert hv using 1
    · rfl
    unfold edsSource growing edsH growV
    rw [show (-1/3 : ℝ) = (2/3 : ℝ) - 1 by norm_num, Real.rpow_sub ht, Real.rpow_one]
    ring

private theorem coasting_solves : Solves (fun _ => 0) coasting coastV := by
  intro t ht
  constructor
  · have dh := (Real.hasDerivAt_rpow_const (x := t) (p := -1/3) (Or.inl ht.ne')).const_mul 2
    have h := (hasDerivAt_const (x := t) (3 : ℝ)).sub dh
    convert h using 1
    · rfl
    unfold coastV
    rw [show (-1/3 : ℝ) - 1 = -4/3 by norm_num]
    ring
  · have hv := (power_slope ht (-4/3)).const_mul (2/3 : ℝ)
    convert hv using 1
    · rfl
    unfold edsH coastV
    ring

theorem growing_and_cut_solve {t : ℝ} (ht : 0 < t) :
    deriv (deriv growing) t + 2 * edsH t * deriv growing t = edsSource t * growing t ∧
    deriv (deriv coasting) t + 2 * edsH t * deriv coasting t = 0 := by
  exact ⟨growing_solves.growth_equation ht, by simpa using coasting_solves.growth_equation ht⟩

/-- The intervention matches both initial data, and switches off only the
self-gravitating perturbation source in the ODE on the same expanding background. -/
theorem matched_data : growing 1 = 1 ∧ coasting 1 = 1 ∧
    deriv growing 1 = 2/3 ∧ deriv coasting 1 = 2/3 := by
  rw [((growing_solves 1 (by norm_num)).1).deriv, ((coasting_solves 1 (by norm_num)).1).deriv]
  norm_num [growing, coasting, growV, coastV]

theorem growth_vs_cut : Tendsto growing atTop atTop ∧
    (∀ t, 1 ≤ t → 1 ≤ coasting t ∧ coasting t < 3) ∧ Tendsto coasting atTop (𝓝 3) := by
  refine ⟨tendsto_rpow_atTop (by norm_num), ?_, ?_⟩
  · intro t ht
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos ht (show (-1/3 : ℝ) ≤ 0 by norm_num)
    have h₀ := Real.rpow_pos_of_pos (show 0 < t by linarith) (-1/3)
    unfold coasting
    constructor <;> linarith
  · have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)
    have h' := (tendsto_const_nhds (x := (3 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul h)
    change Tendsto (fun t : ℝ => 3 - 2 * t ^ (-1/3 : ℝ)) atTop (𝓝 3)
    simpa [neg_div] using h'


/-- Realize the growing solution as an actual solution of the continuity,
Euler and Poisson system for every signed Fourier amplitude and nonzero k. -/
noncomputable def growingMode (ε k : ℝ) (hk : 0 < k) : DustMode edsScale edsH edsSource k where
  k_pos := hk
  scale_pos := fun t ht => Real.rpow_pos_of_pos ht _
  scale_rate := by
    intro t ht
    have h := Real.hasDerivAt_rpow_const (x := t) (p := 2/3) (Or.inl ht.ne')
    change HasDerivAt (fun s : ℝ => s ^ (2/3 : ℝ)) _ t
    rw [← (eds_background ht).1]
    exact h.differentiableAt.hasDerivAt
  contrast := fun t => ε * growing t
  divergence := fun t => -(ε * growV t)
  potential := fun _ => -(2*ε)/(3*k^2)
  poisson := fun t ht => growing_potential_constant hk ht ε
  continuity := by
    intro t ht
    simpa only [neg_neg] using ((growing_solves t ht).1).const_mul ε
  euler := by
    intro t ht
    have h := (((growing_solves t ht).2).const_mul ε).neg
    have ha : edsScale t ≠ 0 := (Real.rpow_pos_of_pos ht (2/3 : ℝ)).ne'
    have hΦ := growing_potential_constant hk ht ε
    convert h using 1
    field_simp [ha, hk.ne'] at hΦ ⊢
    linarith

end Unification.CosmologicalFeedback
