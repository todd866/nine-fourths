import NeuroImaging.Spin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bloch Equations, Rotating Frame, RF Pulses, and the Ernst Angle

Standard MRI spin-ensemble dynamics:
* Lab-frame and rotating-frame Bloch differential equations with longitudinal relaxation `T₁`
  and transverse relaxation `T₂` (`BlochParams`, `IsBlochSolution`, `toRotatingFrame`,
  `isBlochSolution_iff_rotating`).
* Exact closed-form free relaxation (`freeRelaxation`), proved to solve the Bloch ODE
  (`freeRelaxation_solves`) and to be the unique solution for any initial magnetisation
  (`freeRelaxation_unique`).
* Ideal RF pulses as exact `SO(3)` rotations with flip angle `α = γ B₁ τ` (`flipAngle`,
  `rfPulseX`, `rfPulseY`), lifted to `SU(2)` unitary conjugation on the spin-1/2 density matrix
  (`rfPulseX_blochDensity`).
* Spoiled steady-state longitudinal and transverse magnetisation (`spoiledSteadyMz`,
  `spoiledSteadyTransverse`, `spoiledSteadyMz_unique_fixed_point`) and the global optimality
  of the Ernst angle `α_E = arccos(exp(-TR / T₁))` (`ernstAngle`,
  `ernstAngle_maximises_spoiledSignal`).

## Whole–record ontology reading

* RF pulses act as unitary conjugations (`rfPulseXUnitary`), preserving purity and possessing a
  two-sided CPTP inverse (`rfPulseX_is_reversible_whole`): excitation and refocusing manipulate
  the coherent whole reversibly without writing a record.
* On-resonance transverse relaxation `exp(-t / T₂)` matches `Ontology.t2DephasingChannel`,
  contracting off-diagonal coherences irreversibly (`freeRelaxation_transverse_matches_t2Dephasing`).

## Standard references

* F. Bloch, *Nuclear Induction*, Phys. Rev. 70, 460–474 (1946),
  DOI `10.1103/PhysRev.70.460`.
* R. R. Ernst and W. A. Anderson, *Application of Fourier Transform Spectroscopy to Magnetic
  Resonance*, Rev. Sci. Instrum. 37, 93–102 (1966), DOI `10.1063/1.1719961`.
* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan,
  *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed.,
  Wiley-Blackwell (2014), ISBN 978-0-471-72085-0, Ch. 3–4, 18.
* M. A. Bernstein, K. F. King, and X. J. Zhou, *Handbook of MRI Pulse Sequences*,
  Academic Press / Elsevier (2004), ISBN 978-0-12-092861-3, Ch. 14.
-/

namespace NeuroImaging.Bloch

open Matrix
open Unification
open NeuroImaging.Ontology
open NeuroImaging.Spin

/-! ## 1. Bloch parameters and differential equations -/

/-- Tissue relaxation parameters `(M₀, T₁, T₂)` with strictly positive relaxation times. -/
structure BlochParams where
  M0 : ℝ
  T1 : ℝ
  T2 : ℝ
  hT1 : 0 < T1
  hT2 : 0 < T2

/-- Physical positivity constraint `T₂ ≤ 2 T₁` required by complete positivity of the Bloch
relaxation semigroup (in biological tissues typically `T₂ ≤ T₁`). -/
def BlochParams.PhysicalRelaxation (p : BlochParams) : Prop :=
  p.T2 ≤ 2 * p.T1

/-- Predicate stating that `M : ℝ → Vec3` solves the Bloch equations at angular frequency `ω`:
* `dM_x/dt = ω M_y - M_x / T₂`,
* `dM_y/dt = -ω M_x - M_y / T₂`,
* `dM_z/dt = (M₀ - M_z) / T₁`. -/
def IsBlochSolution (p : BlochParams) (ω : ℝ) (M : ℝ → Vec3) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun s => M s 0) (ω * M t 1 - M t 0 / p.T2) t ∧
    HasDerivAt (fun s => M s 1) (-ω * M t 0 - M t 1 / p.T2) t ∧
    HasDerivAt (fun s => M s 2) ((p.M0 - M t 2) / p.T1) t

/-! ## 2. Rotating reference frame -/

/-- Transform from the laboratory frame into the frame rotating clockwise at `ω_rf`. -/
noncomputable def toRotatingFrame (ω_rf t : ℝ) (v : Vec3) : Vec3 :=
  rotZ (-ω_rf * t) v

/-- Inverse transform from the rotating frame back to the laboratory frame. -/
noncomputable def fromRotatingFrame (ω_rf t : ℝ) (v : Vec3) : Vec3 :=
  rotZ (ω_rf * t) v

theorem fromRotatingFrame_toRotatingFrame (ω_rf t : ℝ) (v : Vec3) :
    fromRotatingFrame ω_rf t (toRotatingFrame ω_rf t v) = v := by
  unfold fromRotatingFrame toRotatingFrame
  rw [rotZ_add]
  have h : -ω_rf * t + ω_rf * t = 0 := by ring
  rw [h, rotZ_zero]

theorem toRotatingFrame_fromRotatingFrame (ω_rf t : ℝ) (v : Vec3) :
    toRotatingFrame ω_rf t (fromRotatingFrame ω_rf t v) = v := by
  unfold fromRotatingFrame toRotatingFrame
  rw [rotZ_add]
  have h : ω_rf * t + -ω_rf * t = 0 := by ring
  rw [h, rotZ_zero]

/-- Passing to the frame rotating at `ω_rf` transforms a Bloch solution at frequency `ω₀` into
a Bloch solution at the residual offset frequency `Δω = ω₀ - ω_rf`. -/
theorem isBlochSolution_toRotatingFrame {p : BlochParams} {ω₀ ω_rf : ℝ} {M : ℝ → Vec3}
    (hM : IsBlochSolution p ω₀ M) :
    IsBlochSolution p (ω₀ - ω_rf) (fun t => toRotatingFrame ω_rf t (M t)) := by
  intro t
  obtain ⟨hx, hy, hz⟩ := hM t
  have hcos : HasDerivAt (fun s => Real.cos (-ω_rf * s)) (ω_rf * Real.sin (-ω_rf * t)) t := by
    have hlin : HasDerivAt (fun s => -ω_rf * s) (-ω_rf) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-ω_rf)
    have h1 : HasDerivAt (fun s => Real.cos (-ω_rf * s)) (-Real.sin (-ω_rf * t) * (-ω_rf)) t :=
      (Real.hasDerivAt_cos (-ω_rf * t)).comp t hlin
    rwa [show -Real.sin (-ω_rf * t) * (-ω_rf) = ω_rf * Real.sin (-ω_rf * t) by ring] at h1
  have hsin : HasDerivAt (fun s => Real.sin (-ω_rf * s)) (-ω_rf * Real.cos (-ω_rf * t)) t := by
    have hlin : HasDerivAt (fun s => -ω_rf * s) (-ω_rf) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-ω_rf)
    have h1 : HasDerivAt (fun s => Real.sin (-ω_rf * s)) (Real.cos (-ω_rf * t) * (-ω_rf)) t :=
      (Real.hasDerivAt_sin (-ω_rf * t)).comp t hlin
    rwa [show Real.cos (-ω_rf * t) * (-ω_rf) = -ω_rf * Real.cos (-ω_rf * t) by ring] at h1
  refine ⟨?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun s => toRotatingFrame ω_rf s (M s) 0)
        ((ω₀ * M t 1 - M t 0 / p.T2) * Real.cos (-ω_rf * t) +
            M t 0 * (ω_rf * Real.sin (-ω_rf * t)) +
          ((-ω₀ * M t 0 - M t 1 / p.T2) * Real.sin (-ω_rf * t) +
            M t 1 * (-ω_rf * Real.cos (-ω_rf * t)))) t :=
      (hx.mul hcos).add (hy.mul hsin)
    rwa [show (ω₀ * M t 1 - M t 0 / p.T2) * Real.cos (-ω_rf * t) +
            M t 0 * (ω_rf * Real.sin (-ω_rf * t)) +
          ((-ω₀ * M t 0 - M t 1 / p.T2) * Real.sin (-ω_rf * t) +
            M t 1 * (-ω_rf * Real.cos (-ω_rf * t))) =
          (ω₀ - ω_rf) * toRotatingFrame ω_rf t (M t) 1 -
            toRotatingFrame ω_rf t (M t) 0 / p.T2 by
        simp only [toRotatingFrame, rotZ, mkVec3_zero, mkVec3_one]; ring] at hd
  · have hd : HasDerivAt (fun s => toRotatingFrame ω_rf s (M s) 1)
        ((-(ω₀ * M t 1 - M t 0 / p.T2)) * Real.sin (-ω_rf * t) +
            (-M t 0) * (-ω_rf * Real.cos (-ω_rf * t)) +
          ((-ω₀ * M t 0 - M t 1 / p.T2) * Real.cos (-ω_rf * t) +
            M t 1 * (ω_rf * Real.sin (-ω_rf * t)))) t :=
      (hx.neg.mul hsin).add (hy.mul hcos)
    rwa [show (-(ω₀ * M t 1 - M t 0 / p.T2)) * Real.sin (-ω_rf * t) +
            (-M t 0) * (-ω_rf * Real.cos (-ω_rf * t)) +
          ((-ω₀ * M t 0 - M t 1 / p.T2) * Real.cos (-ω_rf * t) +
            M t 1 * (ω_rf * Real.sin (-ω_rf * t))) =
          -(ω₀ - ω_rf) * toRotatingFrame ω_rf t (M t) 0 -
            toRotatingFrame ω_rf t (M t) 1 / p.T2 by
        simp only [toRotatingFrame, rotZ, mkVec3_zero, mkVec3_one]; ring] at hd
  · simpa [toRotatingFrame, rotZ] using hz

/-- Equivalence between lab-frame Bloch solutions at `ω₀` and rotating-frame Bloch solutions at
offset `ω₀ - ω_rf`. -/
theorem isBlochSolution_iff_rotating (p : BlochParams) (ω₀ ω_rf : ℝ) (M : ℝ → Vec3) :
    IsBlochSolution p ω₀ M ↔
      IsBlochSolution p (ω₀ - ω_rf) (fun t => toRotatingFrame ω_rf t (M t)) := by
  constructor
  · exact isBlochSolution_toRotatingFrame
  · intro hrot
    have hback := isBlochSolution_toRotatingFrame (ω_rf := -ω_rf) hrot
    have hfreq : ω₀ - ω_rf - -ω_rf = ω₀ := by ring
    have hfun : (fun t => toRotatingFrame (-ω_rf) t (toRotatingFrame ω_rf t (M t))) = M := by
      funext t
      have h : toRotatingFrame (-ω_rf) t = fromRotatingFrame ω_rf t := by
        funext v
        simp [toRotatingFrame, fromRotatingFrame]
      rw [h, fromRotatingFrame_toRotatingFrame]
    rwa [hfreq, hfun] at hback

/-! ## 3. Closed-form free relaxation: existence and uniqueness -/

/-- Closed-form solution of the Bloch equations with offset frequency `Δω` and initial
magnetisation `Minit`. -/
noncomputable def freeRelaxation (p : BlochParams) (Δω : ℝ) (Minit : Vec3) (t : ℝ) : Vec3 :=
  mkVec3
    (Real.exp (-t / p.T2) * (Minit 0 * Real.cos (Δω * t) + Minit 1 * Real.sin (Δω * t)))
    (Real.exp (-t / p.T2) * (-Minit 0 * Real.sin (Δω * t) + Minit 1 * Real.cos (Δω * t)))
    (p.M0 + (Minit 2 - p.M0) * Real.exp (-t / p.T1))

@[simp] theorem freeRelaxation_zero (p : BlochParams) (Δω : ℝ) (Minit : Vec3) :
    freeRelaxation p Δω Minit 0 = Minit := by
  ext i
  fin_cases i <;> simp [freeRelaxation, mkVec3]

/-- Semigroup property of free Bloch relaxation. -/
theorem freeRelaxation_add (p : BlochParams) (Δω : ℝ) (Minit : Vec3) (t₁ t₂ : ℝ) :
    freeRelaxation p Δω (freeRelaxation p Δω Minit t₁) t₂ =
      freeRelaxation p Δω Minit (t₁ + t₂) := by
  have he2 : Real.exp (-t₂ / p.T2) * Real.exp (-t₁ / p.T2) = Real.exp (-(t₁ + t₂) / p.T2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he1 : Real.exp (-t₁ / p.T1) * Real.exp (-t₂ / p.T1) = Real.exp (-(t₁ + t₂) / p.T1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  ext i
  fin_cases i
  · change freeRelaxation p Δω (freeRelaxation p Δω Minit t₁) t₂ 0 =
        freeRelaxation p Δω Minit (t₁ + t₂) 0
    simp only [freeRelaxation, mkVec3_zero, mkVec3_one]
    have hcos : Real.cos (Δω * (t₁ + t₂)) =
        Real.cos (Δω * t₁) * Real.cos (Δω * t₂) - Real.sin (Δω * t₁) * Real.sin (Δω * t₂) := by
      rw [mul_add, Real.cos_add]
    have hsin : Real.sin (Δω * (t₁ + t₂)) =
        Real.sin (Δω * t₁) * Real.cos (Δω * t₂) + Real.cos (Δω * t₁) * Real.sin (Δω * t₂) := by
      rw [mul_add, Real.sin_add]
    rw [hcos, hsin, ← he2]
    ring
  · change freeRelaxation p Δω (freeRelaxation p Δω Minit t₁) t₂ 1 =
        freeRelaxation p Δω Minit (t₁ + t₂) 1
    simp only [freeRelaxation, mkVec3_zero, mkVec3_one]
    have hcos : Real.cos (Δω * (t₁ + t₂)) =
        Real.cos (Δω * t₁) * Real.cos (Δω * t₂) - Real.sin (Δω * t₁) * Real.sin (Δω * t₂) := by
      rw [mul_add, Real.cos_add]
    have hsin : Real.sin (Δω * (t₁ + t₂)) =
        Real.sin (Δω * t₁) * Real.cos (Δω * t₂) + Real.cos (Δω * t₁) * Real.sin (Δω * t₂) := by
      rw [mul_add, Real.sin_add]
    rw [hcos, hsin, ← he2]
    ring
  · change freeRelaxation p Δω (freeRelaxation p Δω Minit t₁) t₂ 2 =
        freeRelaxation p Δω Minit (t₁ + t₂) 2
    simp only [freeRelaxation, mkVec3_two]
    rw [show p.M0 + (Minit 2 - p.M0) * Real.exp (-t₁ / p.T1) - p.M0 =
        (Minit 2 - p.M0) * Real.exp (-t₁ / p.T1) by ring, mul_assoc, he1]

/-- **Closed-form free relaxation solves the Bloch ODE** for all `t : ℝ`. -/
theorem freeRelaxation_solves (p : BlochParams) (Δω : ℝ) (Minit : Vec3) :
    IsBlochSolution p Δω (freeRelaxation p Δω Minit) := by
  intro t
  have he2 : HasDerivAt (fun s => Real.exp (-s / p.T2))
      (-(1 / p.T2) * Real.exp (-t / p.T2)) t := by
    have hlin : HasDerivAt (fun s => -s / p.T2) (-(1 / p.T2)) t := by
      have h : HasDerivAt (fun s => -s / p.T2) (-1 / p.T2) t := (hasDerivAt_id t).neg.div_const p.T2
      rwa [show (-1 : ℝ) / p.T2 = -(1 / p.T2) by ring] at h
    have h := hlin.exp
    rwa [mul_comm] at h
  have he1 : HasDerivAt (fun s => Real.exp (-s / p.T1))
      (-(1 / p.T1) * Real.exp (-t / p.T1)) t := by
    have hlin : HasDerivAt (fun s => -s / p.T1) (-(1 / p.T1)) t := by
      have h : HasDerivAt (fun s => -s / p.T1) (-1 / p.T1) t := (hasDerivAt_id t).neg.div_const p.T1
      rwa [show (-1 : ℝ) / p.T1 = -(1 / p.T1) by ring] at h
    have h := hlin.exp
    rwa [mul_comm] at h
  have hcos : HasDerivAt (fun s => Real.cos (Δω * s)) (-Δω * Real.sin (Δω * t)) t := by
    have h : HasDerivAt (fun s => Real.cos (Δω * s)) (-Real.sin (Δω * t) * Δω) t :=
      (Real.hasDerivAt_cos (Δω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul Δω)
    rwa [show -Real.sin (Δω * t) * Δω = -Δω * Real.sin (Δω * t) by ring] at h
  have hsin : HasDerivAt (fun s => Real.sin (Δω * s)) (Δω * Real.cos (Δω * t)) t := by
    have h : HasDerivAt (fun s => Real.sin (Δω * s)) (Real.cos (Δω * t) * Δω) t :=
      (Real.hasDerivAt_sin (Δω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul Δω)
    rwa [show Real.cos (Δω * t) * Δω = Δω * Real.cos (Δω * t) by ring] at h
  refine ⟨?_, ?_, ?_⟩
  · have hinner : HasDerivAt (fun s => Minit 0 * Real.cos (Δω * s) + Minit 1 * Real.sin (Δω * s))
        (Minit 0 * (-Δω * Real.sin (Δω * t)) + Minit 1 * (Δω * Real.cos (Δω * t))) t :=
      (hcos.const_mul (Minit 0)).add (hsin.const_mul (Minit 1))
    have hd : HasDerivAt (fun s => freeRelaxation p Δω Minit s 0) _ t := he2.mul hinner
    rwa [show -(1 / p.T2) * Real.exp (-t / p.T2) *
            (Minit 0 * Real.cos (Δω * t) + Minit 1 * Real.sin (Δω * t)) +
          Real.exp (-t / p.T2) *
            (Minit 0 * (-Δω * Real.sin (Δω * t)) + Minit 1 * (Δω * Real.cos (Δω * t))) =
          Δω * freeRelaxation p Δω Minit t 1 - freeRelaxation p Δω Minit t 0 / p.T2 by
        simp only [freeRelaxation, mkVec3_zero, mkVec3_one]; field_simp [p.hT2.ne']; ring] at hd
  · have hinner : HasDerivAt (fun s => -Minit 0 * Real.sin (Δω * s) + Minit 1 * Real.cos (Δω * s))
        (-Minit 0 * (Δω * Real.cos (Δω * t)) + Minit 1 * (-Δω * Real.sin (Δω * t))) t :=
      (hsin.const_mul (-Minit 0)).add (hcos.const_mul (Minit 1))
    have hd : HasDerivAt (fun s => freeRelaxation p Δω Minit s 1) _ t := he2.mul hinner
    rwa [show -(1 / p.T2) * Real.exp (-t / p.T2) *
            (-Minit 0 * Real.sin (Δω * t) + Minit 1 * Real.cos (Δω * t)) +
          Real.exp (-t / p.T2) *
            (-Minit 0 * (Δω * Real.cos (Δω * t)) + Minit 1 * (-Δω * Real.sin (Δω * t))) =
          -Δω * freeRelaxation p Δω Minit t 0 - freeRelaxation p Δω Minit t 1 / p.T2 by
        simp only [freeRelaxation, mkVec3_zero, mkVec3_one]; field_simp [p.hT2.ne']; ring] at hd
  · have hd : HasDerivAt (fun s => freeRelaxation p Δω Minit s 2)
        ((Minit 2 - p.M0) * (-(1 / p.T1) * Real.exp (-t / p.T1))) t :=
      (he1.const_mul (Minit 2 - p.M0)).const_add p.M0
    rwa [show (Minit 2 - p.M0) * (-(1 / p.T1) * Real.exp (-t / p.T1)) =
          (p.M0 - freeRelaxation p Δω Minit t 2) / p.T1 by
        simp only [freeRelaxation, mkVec3_two]; field_simp [p.hT1.ne']; ring] at hd

/-- **Uniqueness of the Bloch ODE solution:** every trajectory `M` satisfying `IsBlochSolution`
with `M 0 = Minit` coincides identically with `freeRelaxation p Δω Minit`. -/
theorem freeRelaxation_unique {p : BlochParams} {Δω : ℝ} {Minit : Vec3} {M : ℝ → Vec3}
    (hsol : IsBlochSolution p Δω M) (h0 : M 0 = Minit) :
    ∀ t : ℝ, M t = freeRelaxation p Δω Minit t := by
  have hrot : IsBlochSolution p 0 (fun t => toRotatingFrame Δω t (M t)) := by
    have h := isBlochSolution_toRotatingFrame (ω_rf := Δω) hsol
    simpa [sub_self] using h
  set R : ℝ → Vec3 := fun t => toRotatingFrame Δω t (M t)
  have hR0 : R 0 = Minit := by
    simp [R, toRotatingFrame, rotZ_zero, h0]
  -- Integrating factor helper: if f'(t) = -f(t) / τ then f(t) = exp(-t/τ) * f(0).
  have decay_unique : ∀ (τ : ℝ) (_ : 0 < τ) (f : ℝ → ℝ),
      (∀ t, HasDerivAt f (-f t / τ) t) → ∀ t, f t = Real.exp (-t / τ) * f 0 := by
    intro τ hτ f hf
    let g : ℝ → ℝ := fun s => Real.exp (s / τ) * f s
    have hg : ∀ t, HasDerivAt g 0 t := by
      intro t
      have he : HasDerivAt (fun s => Real.exp (s / τ)) (Real.exp (t / τ) * (1 / τ)) t := by
        have hlin : HasDerivAt (fun s => s / τ) (1 / τ) t := by
          simpa using (hasDerivAt_id t).div_const τ
        exact hlin.exp
      convert he.mul (hf t) using 1
      field_simp [hτ.ne']
      ring
    have hconst : ∀ t, g t = g 0 := fun t =>
      is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
    intro t
    have ht := hconst t
    simp only [g, zero_div, Real.exp_zero, one_mul] at ht
    calc
      f t = Real.exp (-t / τ) * (Real.exp (t / τ) * f t) := by
            rw [← mul_assoc, ← Real.exp_add]
            have : -t / τ + t / τ = 0 := by ring
            rw [this, Real.exp_zero, one_mul]
      _ = Real.exp (-t / τ) * f 0 := by rw [ht]
  have hRx : ∀ t, R t 0 = Real.exp (-t / p.T2) * Minit 0 := by
    have h := decay_unique p.T2 p.hT2 (fun s => R s 0) (fun t => by
      have hd := (hrot t).1
      simpa [neg_div] using hd)
    intro t
    simpa [hR0] using h t
  have hRy : ∀ t, R t 1 = Real.exp (-t / p.T2) * Minit 1 := by
    have h := decay_unique p.T2 p.hT2 (fun s => R s 1) (fun t => by
      have hd := (hrot t).2.1
      simpa [neg_div] using hd)
    intro t
    simpa [hR0] using h t
  have hMz : ∀ t, M t 2 = p.M0 + (Minit 2 - p.M0) * Real.exp (-t / p.T1) := by
    have h := decay_unique p.T1 p.hT1 (fun s => M s 2 - p.M0) (fun t => by
      have hd := (hsol t).2.2.sub_const p.M0
      rwa [show (p.M0 - M t 2) / p.T1 = -(M t 2 - p.M0) / p.T1 by ring] at hd)
    intro t
    have ht := h t
    rw [h0] at ht
    linarith
  intro t
  have hback : M t = fromRotatingFrame Δω t (R t) :=
    (fromRotatingFrame_toRotatingFrame Δω t (M t)).symm
  ext i
  fin_cases i
  · change M t 0 = freeRelaxation p Δω Minit t 0
    rw [hback]
    simp only [fromRotatingFrame, rotZ, mkVec3_zero, freeRelaxation, hRx t, hRy t]
    ring
  · change M t 1 = freeRelaxation p Δω Minit t 1
    rw [hback]
    simp only [fromRotatingFrame, rotZ, mkVec3_one, freeRelaxation, hRx t, hRy t]
    ring
  · exact hMz t

/-! ## 4. RF pulses as rotations and reversible whole operations -/

/-- RF pulse flip angle `α = γ B₁ τ` (radians) for a constant resonant RF amplitude `B₁` of
duration `τ`. -/
def flipAngle (γ B1 τ : ℝ) : ℝ := γ * B1 * τ

/-- Computable rational RF flip angle `α = γ B₁ τ` for golden-vector checks. -/
def flipAngleQ (γ B1 τ : ℚ) : ℚ := γ * B1 * τ

/-- Ideal instantaneous RF pulse about the rotating-frame `+x` axis by flip angle `α`. -/
noncomputable def rfPulseX (α : ℝ) : Vec3 → Vec3 := rotX α

/-- Ideal instantaneous RF pulse about the rotating-frame `+y` axis by flip angle `α`. -/
noncomputable def rfPulseY (α : ℝ) : Vec3 → Vec3 := rotY α

theorem rfPulseX_pi_half_equilibrium (M0 : ℝ) :
    rfPulseX (Real.pi / 2) (mkVec3 0 0 M0) = mkVec3 0 (-M0) 0 := by
  ext i
  fin_cases i <;> simp [rfPulseX, rotX, mkVec3]

theorem rfPulseY_pi_half_equilibrium (M0 : ℝ) :
    rfPulseY (Real.pi / 2) (mkVec3 0 0 M0) = mkVec3 M0 0 0 := by
  ext i
  fin_cases i <;> simp [rfPulseY, rotY, mkVec3]

theorem rfPulseX_pi_inverts_z (v : Vec3) :
    rfPulseX Real.pi v = mkVec3 (v 0) (-v 1) (-v 2) := by
  ext i
  fin_cases i <;> simp [rfPulseX, rotX, mkVec3]

theorem rfPulseY_pi_inverts_x_z (v : Vec3) :
    rfPulseY Real.pi v = mkVec3 (-v 0) (v 1) (-v 2) := by
  ext i
  fin_cases i <;> simp [rfPulseY, rotY, mkVec3]

/-- The `SU(2)` unitary matrix `exp(-i (α/2) σ_x) = cos(α/2) I - i sin(α/2) σ_x` generating
an `x`-axis RF pulse of flip angle `α`. -/
noncomputable def rfPulseXMat (α : ℝ) : DephasingChannel.QubitMatrix :=
  !![(Real.cos (α / 2) : ℂ), -Complex.I * (Real.sin (α / 2) : ℂ);
     -Complex.I * (Real.sin (α / 2) : ℂ), (Real.cos (α / 2) : ℂ)]

private theorem fin2_eq_zero_or_one (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp

private theorem rfPulseXMat_conj (α : ℝ) :
    (rfPulseXMat α)ᴴ =
      !![(Real.cos (α / 2) : ℂ), Complex.I * (Real.sin (α / 2) : ℂ);
         Complex.I * (Real.sin (α / 2) : ℂ), (Real.cos (α / 2) : ℂ)] := by
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
  · simp only [rfPulseXMat, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Complex.star_def, Complex.conj_ofReal]
  · simp only [rfPulseXMat, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg]
  · simp only [rfPulseXMat, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg]
  · simp only [rfPulseXMat, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Complex.star_def, Complex.conj_ofReal]

theorem rfPulseXMat_mem_unitary (α : ℝ) :
    rfPulseXMat α ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change rfPulseXMat α * (rfPulseXMat α)ᴴ = 1
  rw [rfPulseXMat_conj]
  have hsc : (Real.cos (α / 2) : ℂ) ^ 2 + (Real.sin (α / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (α / 2)
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
  · simp only [rfPulseXMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ite_true]
    linear_combination hsc - (Real.sin (α / 2) : ℂ) ^ 2 * Complex.I_sq
  · simp only [rfPulseXMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.zero_ne_one, ite_false]
    ring
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [rfPulseXMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, hne, ite_false]
    ring
  · simp only [rfPulseXMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ite_true]
    linear_combination hsc - (Real.sin (α / 2) : ℂ) ^ 2 * Complex.I_sq

/-- Bundled unitary operator for an `x`-axis RF pulse of flip angle `α`. -/
noncomputable def rfPulseXUnitary (α : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨rfPulseXMat α, rfPulseXMat_mem_unitary α⟩

/-- Unitary conjugation by `rfPulseXUnitary α` acts on `blochDensity` as `rfPulseX α`. -/
theorem rfPulseX_blochDensity (α : ℝ) (v : Vec3) :
    (Physlib.CPTPMap.ofUnitary (rfPulseXUnitary α)).map (blochDensity (v 0) (v 1) (v 2)) =
      blochDensity (rfPulseX α v 0) (rfPulseX α v 1) (rfPulseX α v 2) := by
  change rfPulseXMat α * blochDensity (v 0) (v 1) (v 2) * (rfPulseXMat α)ᴴ = _
  rw [rfPulseXMat_conj]
  have hcos2 : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    have h := Real.cos_two_mul (α / 2)
    have h2 : 2 * (α / 2) = α := by ring
    rw [h2] at h
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hsin2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    have h := Real.sin_two_mul (α / 2)
    have h2 : 2 * (α / 2) = α := by ring
    rw [h2] at h
    exact h
  have hscC : (Real.cos (α / 2) : ℂ) ^ 2 + (Real.sin (α / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (α / 2)
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    (simp only [rfPulseXMat, blochDensity, rfPulseX, rotX, mkVec3_zero, mkVec3_one, mkVec3_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hcos2, hsin2, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one]
     generalize (Real.cos (α / 2) : ℂ) = c at hscC ⊢
     generalize (Real.sin (α / 2) : ℂ) = s at hscC ⊢
     ring_nf
     simp only [Complex.I_sq, hI3])
  · linear_combination (1 / 2 : ℂ) * hscC
  · linear_combination ((v 0 : ℂ) / 2) * hscC
  · linear_combination ((v 0 : ℂ) / 2) * hscC
  · linear_combination (1 / 2 : ℂ) * hscC

/-- **Ontology reading (RF pulse is reversible whole manipulation):**
An ideal RF pulse is unitary, has a two-sided CPTP inverse, and preserves density-matrix purity. -/
theorem rfPulseX_is_reversible_whole (α : ℝ) :
    (∃ Ψ : Physlib.CPTPMap (Fin 2) (Fin 2),
      (∀ X, Ψ.map ((Physlib.CPTPMap.ofUnitary (rfPulseXUnitary α)).map X) = X) ∧
      (∀ Y, (Physlib.CPTPMap.ofUnitary (rfPulseXUnitary α)).map (Ψ.map Y) = Y)) ∧
    (∀ ρ : DephasingChannel.QubitMatrix,
      Correspondence.ViscousZeitlinFluid.purity
        ((Physlib.CPTPMap.ofUnitary (rfPulseXUnitary α)).map ρ) =
      Correspondence.ViscousZeitlinFluid.purity ρ) := by
  have hU : (Physlib.CPTPMap.ofUnitary (rfPulseXUnitary α)).IsUnitary := ⟨rfPulseXUnitary α, rfl⟩
  exact ⟨(Physlib.isUnitary_iff_reversible_cptp _).mp hU, hU.purity_eq⟩

/-- **Ontology reading (on-resonance transverse decay equals the `T₂` dephasing channel):**
When `Δω = 0` and longitudinal magnetisation is at equilibrium (`v 2 = p.M0`), `freeRelaxation`
on the Bloch vector agrees with `Ontology.t2DephasingChannel` on `blochDensity`. -/
theorem freeRelaxation_transverse_matches_t2Dephasing (p : BlochParams) (t : ℝ) (ht : 0 ≤ t)
    (v : Vec3) (hz : v 2 = p.M0) :
    (t2DephasingChannel p.T2 t p.hT2 ht).map (blochDensity (v 0) (v 1) (v 2)) =
      blochDensity (freeRelaxation p 0 v t 0) (freeRelaxation p 0 v t 1)
        (freeRelaxation p 0 v t 2) := by
  rw [t2Dephasing_blochDensity]
  simp [freeRelaxation, hz]

/-! ## 5. Spoiled steady state and Ernst angle optimality -/

/-- One-TR longitudinal update under ideal transverse spoiling (`E₁ = exp(-TR / T₁)`):
`M_z⁺ = M₀ (1 - E₁) + M_z cos α · E₁`. -/
noncomputable def spoiledStepMz (M0 E1 α Mz : ℝ) : ℝ :=
  M0 * (1 - E1) + Mz * Real.cos α * E1

/-- Steady-state pre-pulse longitudinal magnetisation in a spoiled gradient-echo sequence:
`M_z,ss = M₀ (1 - E₁) / (1 - E₁ cos α)`. -/
noncomputable def spoiledSteadyMz (M0 E1 α : ℝ) : ℝ :=
  M0 * (1 - E1) / (1 - E1 * Real.cos α)

/-- Steady-state post-pulse transverse magnetisation magnitude in a spoiled gradient-echo
sequence: `M_xy,ss = M₀ (1 - E₁) sin α / (1 - E₁ cos α)`. -/
noncomputable def spoiledSteadyTransverse (M0 E1 α : ℝ) : ℝ :=
  M0 * (1 - E1) * Real.sin α / (1 - E1 * Real.cos α)

/-- Computable rational steady-state longitudinal magnetisation for golden-vector checks. -/
def spoiledSteadyMzQ (M0 E1 cosα : ℚ) : ℚ :=
  M0 * (1 - E1) / (1 - E1 * cosα)

/-- Computable rational steady-state transverse magnetisation for golden-vector checks. -/
def spoiledSteadyTransverseQ (M0 E1 sinα cosα : ℚ) : ℚ :=
  M0 * (1 - E1) * sinα / (1 - E1 * cosα)

/-- Positivity of the steady-state denominator `1 - E₁ cos α` for `0 < E₁ < 1`. -/
theorem spoiled_denom_pos {E1 : ℝ} (hE1_pos : 0 < E1) (hE1_lt : E1 < 1) (α : ℝ) :
    0 < 1 - E1 * Real.cos α := by
  have hcos : Real.cos α ≤ 1 := Real.cos_le_one α
  nlinarith

/-- `spoiledSteadyMz` is the unique fixed point of `spoiledStepMz` for `0 < E₁ < 1`. -/
theorem spoiledSteadyMz_unique_fixed_point (M0 : ℝ) {E1 : ℝ} (hE1_pos : 0 < E1) (hE1_lt : E1 < 1)
    (α Mz : ℝ) :
    spoiledStepMz M0 E1 α Mz = Mz ↔ Mz = spoiledSteadyMz M0 E1 α := by
  have hden : 0 < 1 - E1 * Real.cos α := spoiled_denom_pos hE1_pos hE1_lt α
  unfold spoiledStepMz spoiledSteadyMz
  constructor
  · intro h
    rw [eq_div_iff hden.ne']
    linarith
  · intro h
    rw [h]
    field_simp [hden.ne']
    ring

/-- The Ernst angle `α_E = arccos E₁` (with `E₁ = exp(-TR / T₁)`). -/
noncomputable def ernstAngle (E1 : ℝ) : ℝ := Real.arccos E1

/-- Exact closed form of the spoiled transverse signal evaluated at the Ernst angle:
`M_xy,ss(α_E) = M₀ (1 - E₁) / √(1 - E₁²)`. -/
theorem spoiledSteadyTransverse_at_ernstAngle (M0 : ℝ) {E1 : ℝ} (hE1_pos : 0 < E1)
    (hE1_lt : E1 < 1) :
    spoiledSteadyTransverse M0 E1 (ernstAngle E1) =
      M0 * (1 - E1) / Real.sqrt (1 - E1 ^ 2) := by
  unfold spoiledSteadyTransverse ernstAngle
  have hE1_mem : -1 ≤ E1 ∧ E1 ≤ 1 := ⟨by linarith, hE1_lt.le⟩
  rw [Real.cos_arccos hE1_mem.1 hE1_mem.2, Real.sin_arccos]
  have hpos : 0 < 1 - E1 ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - E1 ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (1 - E1 ^ 2) * Real.sqrt (1 - E1 ^ 2) = 1 - E1 ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have hden : 1 - E1 * E1 = Real.sqrt (1 - E1 ^ 2) * Real.sqrt (1 - E1 ^ 2) := by
    rw [hsq]
    ring
  rw [hden, mul_div_mul_right _ _ hsqrt_pos.ne']

/-- **Ernst angle theorem (Ernst & Anderson 1966):**
For `M₀ > 0` and `0 < E₁ < 1`, the Ernst angle `α_E = arccos E₁` globally maximises the
spoiled steady-state transverse signal over all flip angles `α : ℝ`, with equality when
`cos α = E₁` and `sin α ≥ 0`. -/
theorem ernstAngle_maximises_spoiledSignal {M0 E1 : ℝ} (hM0 : 0 < M0)
    (hE1_pos : 0 < E1) (hE1_lt : E1 < 1) (α : ℝ) :
    spoiledSteadyTransverse M0 E1 α ≤ spoiledSteadyTransverse M0 E1 (ernstAngle E1) := by
  rw [spoiledSteadyTransverse_at_ernstAngle M0 hE1_pos hE1_lt]
  unfold spoiledSteadyTransverse
  have hden : 0 < 1 - E1 * Real.cos α := spoiled_denom_pos hE1_pos hE1_lt α
  have h1mE : 0 < 1 - E1 := by linarith
  have hpos : 0 < 1 - E1 ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 - E1 ^ 2) := Real.sqrt_pos.mpr hpos
  have hnum : 0 < M0 * (1 - E1) := mul_pos hM0 h1mE
  rw [div_le_div_iff₀ hden hsqrt]
  by_cases hsin : Real.sin α ≤ 0
  · have hlhs : M0 * (1 - E1) * Real.sin α * Real.sqrt (1 - E1 ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hnum.le hsin) hsqrt.le
    have hrhs : 0 ≤ M0 * (1 - E1) * (1 - E1 * Real.cos α) := mul_nonneg hnum.le hden.le
    linarith
  · have hsin_pos : 0 < Real.sin α := lt_of_not_ge hsin
    -- Reduce to sin α * √(1 - E₁²) ≤ 1 - E₁ cos α via the exact square identity:
    -- (1 - E₁ cos α)² - (1 - E₁²) sin² α = (cos α - E₁)² ≥ 0.
    have hkey : Real.sin α * Real.sqrt (1 - E1 ^ 2) ≤ 1 - E1 * Real.cos α := by
      have hsq : (Real.sin α * Real.sqrt (1 - E1 ^ 2)) ^ 2 ≤ (1 - E1 * Real.cos α) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hpos.le]
        have hsc := Real.sin_sq_add_cos_sq α
        have hid :
            (1 - E1 * Real.cos α) ^ 2 - Real.sin α ^ 2 * (1 - E1 ^ 2) =
              (Real.cos α - E1) ^ 2 := by
          nlinarith
        nlinarith [sq_nonneg (Real.cos α - E1)]
      nlinarith [mul_pos hsin_pos hsqrt, hden]
    calc
      M0 * (1 - E1) * Real.sin α * Real.sqrt (1 - E1 ^ 2)
        = (M0 * (1 - E1)) * (Real.sin α * Real.sqrt (1 - E1 ^ 2)) := by ring
      _ ≤ (M0 * (1 - E1)) * (1 - E1 * Real.cos α) :=
          mul_le_mul_of_nonneg_left hkey hnum.le

end NeuroImaging.Bloch

#print axioms NeuroImaging.Bloch.fromRotatingFrame_toRotatingFrame
#print axioms NeuroImaging.Bloch.toRotatingFrame_fromRotatingFrame
#print axioms NeuroImaging.Bloch.isBlochSolution_toRotatingFrame
#print axioms NeuroImaging.Bloch.isBlochSolution_iff_rotating
#print axioms NeuroImaging.Bloch.freeRelaxation_zero
#print axioms NeuroImaging.Bloch.freeRelaxation_add
#print axioms NeuroImaging.Bloch.freeRelaxation_solves
#print axioms NeuroImaging.Bloch.freeRelaxation_unique
#print axioms NeuroImaging.Bloch.rfPulseX_pi_half_equilibrium
#print axioms NeuroImaging.Bloch.rfPulseY_pi_half_equilibrium
#print axioms NeuroImaging.Bloch.rfPulseX_pi_inverts_z
#print axioms NeuroImaging.Bloch.rfPulseY_pi_inverts_x_z
#print axioms NeuroImaging.Bloch.rfPulseXMat_mem_unitary
#print axioms NeuroImaging.Bloch.rfPulseX_blochDensity
#print axioms NeuroImaging.Bloch.rfPulseX_is_reversible_whole
#print axioms NeuroImaging.Bloch.freeRelaxation_transverse_matches_t2Dephasing
#print axioms NeuroImaging.Bloch.spoiledSteadyMz_unique_fixed_point
#print axioms NeuroImaging.Bloch.spoiledSteadyTransverse_at_ernstAngle
#print axioms NeuroImaging.Bloch.ernstAngle_maximises_spoiledSignal
