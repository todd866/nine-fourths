import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two pressure impulses on a two-fluid growing perturbation

Density at one observation time need not determine relative velocity even when
the entire signed density transfer is known at all wavenumbers. Each impulse
changes baryon momentum according to the baryon density arriving at that time.
This is a linear calculation with idealized instantaneous positive pressure
episodes. All transfer amplitudes refer to one fixed growing initial mode.
-/
namespace Unification.CosmologicalThermalMemory

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The kick is identity minus a rank-at-most-one operator. Its perturbation
is a scalar multiple of one momentum direction for every incoming state. -/
noncomputable def pressureKick (density : V →ₗ[ℝ] ℝ) (momentum : V) (k J : ℝ) :
    V →ₗ[ℝ] V := LinearMap.id - (k^2 * J) • density.smulRight momentum

theorem pressureKick_apply (density : V →ₗ[ℝ] ℝ) (momentum s : V) (k J : ℝ) :
    pressureKick density momentum k J s = s - (k^2 * J * density s) • momentum := by
  simp [pressureKick, LinearMap.smulRight_apply, smul_smul]

/-- First pulse, pressureless propagation, second pulse on the perturbed density,
and pressureless propagation to the observation. The two pulse covectors and
momentum directions may use different bases at the two epochs. -/
noncomputable def twoEpisodes (d₁ d₂ : V →ₗ[ℝ] ℝ) (e₁ e₂ : V) (P Q : V →ₗ[ℝ] V)
    (k J₁ J₂ : ℝ) : V →ₗ[ℝ] V :=
  Q.comp ((pressureKick d₂ e₂ k J₂).comp (P.comp (pressureKick d₁ e₁ k J₁)))

theorem transfer_expansion (out d₁ d₂ : V →ₗ[ℝ] ℝ) (e₁ e₂ s : V) (P Q : V →ₗ[ℝ] V)
    (k J₁ J₂ : ℝ) :
    out (twoEpisodes d₁ d₂ e₁ e₂ P Q k J₁ J₂ s) = out (Q (P s))
    - k^2 * (J₁ * d₁ s * out (Q (P e₁)) + J₂ * d₂ (P s) * out (Q e₂))
    + k^4 * J₁ * J₂ * d₁ s * d₂ (P e₁) * out (Q e₂) := by
  simp only [twoEpisodes, LinearMap.comp_apply, pressureKick_apply, map_sub, map_smul,
    smul_eq_mul]
  ring

/-- Symmetry of the quadratic interaction in the pulse weights removes the
whole fourth-order-in-wavenumber contribution from the swapped difference. -/
theorem swapped_difference (out d₁ d₂ : V →ₗ[ℝ] ℝ) (e₁ e₂ s : V) (P Q : V →ₗ[ℝ] V)
    (k J₁ J₂ : ℝ) :
    out (twoEpisodes d₁ d₂ e₁ e₂ P Q k J₂ J₁ s)
    - out (twoEpisodes d₁ d₂ e₁ e₂ P Q k J₁ J₂ s)
    = k^2 * (J₁-J₂) * (d₁ s * out (Q (P e₁)) - d₂ (P s) * out (Q e₂)) := by
  rw [transfer_expansion, transfer_expansion]
  ring

theorem matched_density_all_wavenumbers (out d₁ d₂ : V →ₗ[ℝ] ℝ) (e₁ e₂ s : V)
    (P Q : V →ₗ[ℝ] V) (J₁ J₂ : ℝ)
    (matched : d₁ s * out (Q (P e₁)) = d₂ (P s) * out (Q e₂)) :
    ∀ k : ℝ, out (twoEpisodes d₁ d₂ e₁ e₂ P Q k J₂ J₁ s) =
      out (twoEpisodes d₁ d₂ e₁ e₂ P Q k J₁ J₂ s) := by
  intro k
  apply sub_eq_zero.mp
  simpa only [matched, sub_self, mul_zero] using swapped_difference out d₁ d₂ e₁ e₂ s P Q k J₁ J₂

theorem relative_velocity_split (vel d₁ d₂ : V →ₗ[ℝ] ℝ) (e₁ e₂ s : V)
    (P Q : V →ₗ[ℝ] V) (k J₁ J₂ : ℝ)
    (h₁ : vel (Q (P e₁)) = 1) (h₂ : vel (Q e₂) = 1) :
    vel (twoEpisodes d₁ d₂ e₁ e₂ P Q k J₂ J₁ s)
    - vel (twoEpisodes d₁ d₂ e₁ e₂ P Q k J₁ J₂ s)
    = k^2 * (J₁-J₂) * (d₁ s - d₂ (P s)) := by
  simpa only [h₁, h₂, mul_one] using swapped_difference vel d₁ d₂ e₁ e₂ s P Q k J₁ J₂

/-! ## Einstein–de Sitter growing, decaying and relative modes

Use x = √(a/a_observation) and a momentum proportional to a² times the
cosmic-time derivative, normalized to d/d(1−1/x). The pressureless total
density has solutions x² and x⁻³. Relative density has solutions 1 and
1−1/x. Their four amplitudes are constants between impulses, so pressureless
propagation in this *mode-amplitude basis* is the identity. The physical
density covector and the pure momentum kick both depend on the epoch.
-/

abbrev ModeState := Fin 4 → ℝ

noncomputable def component (i : Fin 4) : ModeState →ₗ[ℝ] ℝ := LinearMap.proj i

noncomputable def relativeDensity (x : ℝ) : ModeState →ₗ[ℝ] ℝ :=
  component 2 + (1 - 1/x) • component 3

noncomputable def relativeVelocity : ModeState →ₗ[ℝ] ℝ := component 3

noncomputable def totalDensity (x : ℝ) : ModeState →ₗ[ℝ] ℝ :=
  x^2 • component 0 + (1/x^3) • component 1

noncomputable def totalVelocity (x : ℝ) : ModeState →ₗ[ℝ] ℝ :=
  (2*x^3) • component 0 - (3/x^2) • component 1

/-- With baryon fraction f, δ_b = δ_m + (1−f)(δ_b−δ_c). -/
noncomputable def baryonDensity (f x : ℝ) : ModeState →ₗ[ℝ] ℝ :=
  totalDensity x + (1-f) • relativeDensity x

/-- Coefficients produced by adding one unit to the baryon momentum and zero
to the other fluid momentum. Both instantaneous physical densities stay fixed. -/
noncomputable def baryonMomentumKick (f x : ℝ) : ModeState :=
  ![f/(5*x^3), -f*x^2/5, 1/x-1, 1]

def growing : ModeState := ![1,0,0,0]

theorem kick_is_pure_baryon_momentum (f : ℝ) {x : ℝ} (hx : x ≠ 0) :
    totalDensity x (baryonMomentumKick f x) = 0 ∧
    relativeDensity x (baryonMomentumKick f x) = 0 ∧
    totalVelocity x (baryonMomentumKick f x) = f ∧
    relativeVelocity (baryonMomentumKick f x) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [totalDensity, relativeDensity, totalVelocity, relativeVelocity, baryonMomentumKick,
      component, smul_eq_mul] <;> field_simp <;> ring

private theorem growing_density (f x : ℝ) : baryonDensity f x growing = x^2 := by
  simp [baryonDensity, totalDensity, relativeDensity, growing, component]

private theorem drift_at_observation (f x : ℝ) :
    relativeDensity 1 (baryonMomentumKick f x) = 1/x - 1 := by
  simp [relativeDensity, component, baryonMomentumKick]

private theorem momentum_at_observation (f x : ℝ) :
    relativeVelocity (baryonMomentumKick f x) = 1 := by
  simp [relativeVelocity, component, baryonMomentumKick]

theorem complementary_eds_weights {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x + y = 1) : x^2*(1/x-1) = y^2*(1/y-1) := by
  have reduce (z : ℝ) (hz : 0 < z) : z^2*(1/z-1) = z*(1-z) := by
    field_simp
  rw [reduce x hx, reduce y hy]
  nlinarith

noncomputable def edsEpisodes (f x y k A B : ℝ) : ModeState :=
  twoEpisodes (baryonDensity f x) (baryonDensity f y) (baryonMomentumKick f x)
    (baryonMomentumKick f y) LinearMap.id LinearMap.id k A B growing

/-- For complementary impulse epochs the *signed relative density* at the
observation is identical at every k. Relative momentum distinguishes the two
histories. This is valid at any baryon fraction, including finite backreaction. -/
theorem eds_density_velocity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x+y=1)
    (f A B k : ℝ) :
    relativeDensity 1 (edsEpisodes f x y k B A) =
      relativeDensity 1 (edsEpisodes f x y k A B) ∧
    relativeVelocity (edsEpisodes f x y k B A) - relativeVelocity (edsEpisodes f x y k A B)
      = k^2*(A-B)*(x^2-y^2) := by
  unfold edsEpisodes
  constructor
  · apply matched_density_all_wavenumbers
    simpa only [LinearMap.id_apply, growing_density, drift_at_observation] using
      complementary_eds_weights hx hy h
  · simpa only [LinearMap.id_apply, growing_density] using
      relative_velocity_split relativeVelocity (baryonDensity f x) (baryonDensity f y)
        (baryonMomentumKick f x) (baryonMomentumKick f y) growing LinearMap.id LinearMap.id k A B
        (momentum_at_observation f x) (momentum_at_observation f y)

theorem positive_pulse_example (f k : ℝ) :
    relativeDensity 1 (edsEpisodes f (1/4) (3/4) k 1 2) =
      relativeDensity 1 (edsEpisodes f (1/4) (3/4) k 2 1) ∧
    relativeVelocity (edsEpisodes f (1/4) (3/4) k 1 2) -
      relativeVelocity (edsEpisodes f (1/4) (3/4) k 2 1) = -(k^2)/2 := by
  obtain ⟨hd,hv⟩ := eds_density_velocity (x := 1/4) (y := 3/4)
    (by norm_num) (by norm_num) (by norm_num) f 2 1 k
  refine ⟨hd, ?_⟩
  rw [hv]
  ring

/-- At nonzero baryon fraction the absolute baryon-density readout has an
additional contribution from the total matter growing and decaying modes. -/
theorem absolute_baryon_weight (f : ℝ) {x : ℝ} (hx : 0 < x) :
    x^2 * baryonDensity f 1 (baryonMomentumKick f x) =
      f/5 * (1/x - x^4) + (1-f)*x*(1-x) := by
  simp [baryonDensity, totalDensity, relativeDensity, component, baryonMomentumKick]
  field_simp
  ring

/-- Positive baryon fraction breaks the relative-density coincidence in the
absolute baryon density of exactly the same histories. -/
theorem positive_example_absolute_density (f k : ℝ) :
    baryonDensity f 1 (edsEpisodes f (1/4) (3/4) k 1 2) -
    baryonDensity f 1 (edsEpisodes f (1/4) (3/4) k 2 1) = (143/240 : ℝ)*f*k^2 := by
  unfold edsEpisodes
  rw [swapped_difference]
  simp only [LinearMap.id_apply, growing_density,
    absolute_baryon_weight f (x := 1/4) (by norm_num),
    absolute_baryon_weight f (x := 3/4) (by norm_num)]
  ring

end Unification.CosmologicalThermalMemory

#print axioms Unification.CosmologicalThermalMemory.transfer_expansion
#print axioms Unification.CosmologicalThermalMemory.swapped_difference
#print axioms Unification.CosmologicalThermalMemory.matched_density_all_wavenumbers
#print axioms Unification.CosmologicalThermalMemory.relative_velocity_split
#print axioms Unification.CosmologicalThermalMemory.kick_is_pure_baryon_momentum
#print axioms Unification.CosmologicalThermalMemory.eds_density_velocity
#print axioms Unification.CosmologicalThermalMemory.positive_pulse_example
#print axioms Unification.CosmologicalThermalMemory.absolute_baryon_weight
#print axioms Unification.CosmologicalThermalMemory.positive_example_absolute_density
