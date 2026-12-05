import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # A fixed sensor in an advected incompressible Euler shear

A constant horizontal velocity transports a transverse profile on the square
of side 2π with periodic boundary conditions. Curl at a fixed point gives an
Eulerian time record whose frequencies are set by drift and spatial wavenumber.
-/

namespace Unification.AdvectedEulerSensor

/-- The velocity is evaluated at time `t` and at the spatial point `(x,y)`. -/
def velocity (U : ℝ) (g : ℝ → ℝ) (t x _y : ℝ) : ℝ × ℝ :=
  (U, g (x - U * t))

/-- Scalar vorticity, with orientation ∂ₓv₂ − ∂ᵧv₁. -/
noncomputable def vorticity (v : ℝ → ℝ → ℝ → ℝ × ℝ) (t x y : ℝ) : ℝ :=
  deriv (fun X => (v t X y).2) x - deriv (fun Y => (v t x Y).1) y

/-- Pointwise divergence and the two primitive-variable momentum equations at unit density. -/
def SatisfiesEuler (v : ℝ → ℝ → ℝ → ℝ × ℝ) (p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t x y,
    deriv (fun X => (v t X y).1) x + deriv (fun Y => (v t x Y).2) y = 0 ∧
    deriv (fun T => (v T x y).1) t +
      (v t x y).1 * deriv (fun X => (v t X y).1) x +
      (v t x y).2 * deriv (fun Y => (v t x Y).1) y + deriv (fun X => p t X y) x = 0 ∧
    deriv (fun T => (v T x y).2) t +
      (v t x y).1 * deriv (fun X => (v t X y).2) x +
      (v t x y).2 * deriv (fun Y => (v t x Y).2) y + deriv (fun Y => p t x Y) y = 0

private theorem horizontal_deriv {g : ℝ → ℝ} {a U t x : ℝ}
    (h : HasDerivAt g a (x - U * t)) :
    HasDerivAt (fun X => g (X - U * t)) a x := by
  simpa [Function.comp_def] using h.comp x ((hasDerivAt_id x).sub_const (U*t))

private theorem temporal_deriv {g : ℝ → ℝ} {a U t x : ℝ}
    (h : HasDerivAt g a (x - U * t)) :
    HasDerivAt (fun T => g (x - U * T)) (a * (-U)) t := by
  simpa [Function.comp_def] using
    h.comp t ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul U))

/-- The time derivative −Ug′ cancels the horizontal advection Ug′. -/
theorem advected_shear_euler (U P : ℝ) {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    SatisfiesEuler (velocity U g) (fun _ _ _ => P) := by
  intro t x y
  have h := (hg (x - U*t)).hasDerivAt
  simp [velocity, (horizontal_deriv h).deriv, (temporal_deriv h).deriv]
  ring

/-- A 2π-periodic transverse profile gives periodic boundary values in both directions. -/
theorem periodic_square (U t : ℝ) {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi)) :
    (∀ y, Function.Periodic (fun x => velocity U g t x y) (2 * Real.pi)) ∧
    (∀ x, Function.Periodic (fun y => velocity U g t x y) (2 * Real.pi)) := by
  constructor
  · intro y x
    simp [velocity, show x + 2 * Real.pi - U*t = (x - U*t) + 2*Real.pi by ring, hg _]
  · intro x y; rfl

theorem shear_vorticity {g : ℝ → ℝ} {a U t x : ℝ} (y : ℝ)
    (hg : HasDerivAt g a (x - U * t)) : vorticity (velocity U g) t x y = a := by
  simp [vorticity, velocity, (horizontal_deriv hg).deriv]

/-- The two sine amplitudes give both vorticity harmonics unit amplitude. -/
noncomputable def twoModeProfile (x : ℝ) : ℝ :=
  Real.sin (2*x)/2 + Real.sin (3*x)/3

theorem twoModeProfile_deriv (x : ℝ) :
    HasDerivAt twoModeProfile (Real.cos (2*x) + Real.cos (3*x)) x := by
  have h2 := ((hasDerivAt_id x).const_mul 2).sin.div_const 2
  have h3 := ((hasDerivAt_id x).const_mul 3).sin.div_const 3
  convert h2.add h3 using 1
  · rfl
  · dsimp; ring

/-- The transported profile gives the two calibration tones at any fixed sensor. -/
theorem fixed_point_record (U t x y : ℝ) :
    vorticity (velocity U twoModeProfile) t x y =
      Real.cos (2 * (x - U*t)) + Real.cos (3 * (x - U*t)) :=
  shear_vorticity y (twoModeProfile_deriv _)

theorem twoModeProfile_periodic : Function.Periodic twoModeProfile (2 * Real.pi) := by
  intro x
  unfold twoModeProfile
  rw [mul_add, mul_add, show (2 : ℝ) * (2*Real.pi) = (2 : ℕ) * (2*Real.pi) by norm_num,
    Real.sin_add_nat_mul_two_pi, show (3 : ℝ) * (2*Real.pi) = (3 : ℕ) * (2*Real.pi) by norm_num,
    Real.sin_add_nat_mul_two_pi]

/-- This two-mode velocity is a solution on the periodic square at every drift speed. -/
theorem two_mode_euler (U P : ℝ) : SatisfiesEuler (velocity U twoModeProfile) (fun _ _ _ => P) ∧
    ∀ t, (∀ y, Function.Periodic (fun x => velocity U twoModeProfile t x y) (2 * Real.pi)) ∧
      (∀ x, Function.Periodic (fun y => velocity U twoModeProfile t x y) (2 * Real.pi)) :=
  ⟨advected_shear_euler U P (fun x => (twoModeProfile_deriv x).differentiableAt),
    fun t => periodic_square U t twoModeProfile_periodic⟩

/-- Vorticity at the fixed origin. -/
noncomputable def sensor (U t : ℝ) : ℝ :=
  vorticity (velocity U twoModeProfile) t 0 0

theorem sensor_record (U t : ℝ) : sensor U t = Real.cos ((2*U)*t) + Real.cos ((3*U)*t) := by
  rw [sensor, shear_vorticity _ (twoModeProfile_deriv _)]
  simp only [zero_sub, mul_neg, Real.cos_neg, mul_assoc]

/-- Changing the positive horizontal speed rescales both angular frequencies together. -/
theorem line_ratio {U : ℝ} (hU : 0 < U) : (3*U)/(2*U) = 3/2 := by
  field_simp [hU.ne']

theorem sensor_periodic : Function.Periodic (sensor 1) (2*Real.pi) := by
  intro t
  simp only [sensor_record, mul_one, mul_add]
  rw [show (2 : ℝ) * (2*Real.pi) = (2 : ℕ) * (2*Real.pi) by norm_num,
    Real.cos_add_nat_mul_two_pi, show (3 : ℝ) * (2*Real.pi) = (3 : ℕ) * (2*Real.pi) by norm_num,
    Real.cos_add_nat_mul_two_pi]

/-- The full period group follows from simultaneous maximization of the two cosines at zero. -/
theorem sensor_period_iff {T : ℝ} :
    Function.Periodic (sensor 1) T ↔ ∃ n : ℤ, (n : ℝ) * (2*Real.pi) = T := by
  constructor
  · intro h
    have hsum := h 0
    simp only [zero_add, sensor_record, mul_one, mul_zero, Real.cos_zero] at hsum
    have h2 : Real.cos (2*T) = 1 := by linarith [Real.cos_le_one (2*T), Real.cos_le_one (3*T)]
    have h3 : Real.cos (3*T) = 1 := by linarith [Real.cos_le_one (2*T), Real.cos_le_one (3*T)]
    obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp h2
    obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp h3
    refine ⟨n-m, ?_⟩
    rw [Int.cast_sub, sub_mul, hn, hm]
    ring
  · rintro ⟨n,rfl⟩
    exact sensor_periodic.int_mul n

end Unification.AdvectedEulerSensor

#print axioms Unification.AdvectedEulerSensor.advected_shear_euler
#print axioms Unification.AdvectedEulerSensor.periodic_square
#print axioms Unification.AdvectedEulerSensor.shear_vorticity
#print axioms Unification.AdvectedEulerSensor.twoModeProfile_deriv
#print axioms Unification.AdvectedEulerSensor.fixed_point_record
#print axioms Unification.AdvectedEulerSensor.twoModeProfile_periodic
#print axioms Unification.AdvectedEulerSensor.two_mode_euler
#print axioms Unification.AdvectedEulerSensor.sensor_record
#print axioms Unification.AdvectedEulerSensor.line_ratio
#print axioms Unification.AdvectedEulerSensor.sensor_periodic
#print axioms Unification.AdvectedEulerSensor.sensor_period_iff
