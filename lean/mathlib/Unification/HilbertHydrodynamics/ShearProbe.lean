import Unification.HilbertHydrodynamics.ShearEvolution

/-!
# Recovering the three-wave energy current from real velocity samples

In the periodic coordinates (Y,Z), write h = exp(i Y), r = exp(2 i Z).
The first component at a site is twice the real part of h(r x + r² y).
The second is twice the real part of r a. These formulas include the
conjugate waves. Two values of h and four values of r give eight sites.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PrimeOrbitStates OrbitSector Filter
open scoped Topology

/-- The two nonzero real velocity components at a site. -/
def site (a x y h r : ℂ) : ℝ × ℝ :=
  (2 * (h * (r * x + r ^ 2 * y)).re, 2 * (r * a).re)

def pairEnergy (v : ℂ → ℂ → ℝ × ℝ) (r : ℂ) : ℝ :=
  (v 1 r).1 ^ 2 + (v Complex.I r).1 ^ 2

def current (v : ℂ → ℂ → ℝ × ℝ) : ℝ :=
  ((v 1 Complex.I).2 * (pairEnergy v 1 - pairEnergy v (-1)) -
   (v 1 1).2 * (pairEnergy v Complex.I - pairEnergy v (-Complex.I))) / 32

theorem real_samples (a x y : ℂ) :
    current (site a x y) =
      (Complex.normSq (a * x) + Complex.normSq y - mixed a x y) / 2 := by
  simp [current, pairEnergy, site, mixed, Complex.normSq_apply, sq]
  ring

theorem sampling_invariant {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (a x y : ℂ) :
    current (site (p * a) (q * x) (p * q * y)) = current (site a x y) := by
  rw [real_samples, real_samples, mixed_invariant hp hq, show p * a * (q * x) =
    (p * q) * (a * x) by ring, map_mul, map_mul Complex.normSq (p * q) y,
    Complex.normSq_eq_norm_sq (p * q)]
  simp [hp, hq]

theorem sampling_exact (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) (b y ν : ℝ) {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    current (site (p * (Complex.I * b)) (q * 1) (p * q * y)) - 5 * ν =
      slope T ν ⟨ray 2, hl⟩ (field T b (packet y)) := by
  rw [sampling_invariant hp hq, real_samples, low_slope T hc hl hh]
  simp [mixed, Complex.normSq_apply]
  ring

/-- The extra mode at axial index 4 + 2L adds the term h r^(L+2) z.
Its phase relative to the high ray is r^L. -/
def extraSite (L : ℕ) (a x y z h r : ℂ) : ℝ × ℝ :=
  site a x (y + r ^ L * z) h r

def extended (L : ℕ) (y : ℝ) : State :=
  packet y + lp.single (E := fun _ : ℕ => ℂ) 2 (4 + 2 * L) (-y)

theorem extended_at (L : ℕ) (y : ℝ) (n : ℕ) :
    extended L y n = packet y n + (if n = 4 + 2 * L then -(y : ℂ) else 0) := by
  by_cases h : n = 4 + 2 * L
  · subst n
    simp [extended]
  · simp [extended, h]

/-- Evaluate the real velocity from the four positive Fourier coefficients
and their conjugates. This formula applies on the stated support. -/
def observe (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) (L : ℕ) (hz : ray (4 + 2 * L) ∈ T.K) (u : ModeField T) :=
  extraSite L (u ⟨carrier, hc⟩ 1) (u ⟨ray 2, hl⟩ 0)
    (u ⟨ray 4, hh⟩ 0) (u ⟨ray (4 + 2 * L), hz⟩ 0)

theorem observe_value (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) {L : ℕ} (hL : 0 < L) (hz : ray (4 + 2 * L) ∈ T.K)
    (b y : ℝ) (h r : ℂ) :
    observe T hc hl hh L hz (field T b (extended L y)) h r =
      site (Complex.I * b) 1 ((1 - r ^ L) * y) h r := by
  have hs : shear b carrier = Complex.I * b := by
    simp [shear, show carrier ≠ -carrier by decide]
  have h₂ : 2 ≠ 4 + 2 * L := by omega
  simp [observe, extraSite, field, velocity, hs, signal_at, extended_at, packet_at, h₂,
    Ne.symm h₂, hL.ne']
  congr 1
  ring

theorem extended_slope (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) {L : ℕ} (hL : 0 < L) (b y ν : ℝ) :
    slope T ν ⟨ray 2, hl⟩ (field T b (extended L y)) = -b * y - 5 * ν := by
  rw [← low_slope T hc hl hh b y ν]
  have h (n : ℕ) (hn : n ≠ 4 + 2 * L) : along T b (extended L y) n = along T b (packet y) n := by
    simp [along, extended_at, hn]
  have hv : field T b (extended L y) ⟨ray 2, hl⟩ = field T b (packet y) ⟨ray 2, hl⟩ := by
    simp [field, velocity, signal_at, extended_at, show 2 ≠ 4 + 2 * L by omega]
  have eqn (x : State) : navierQuad T (field T b x) (field T b x) ⟨ray 2, hl⟩ =
      along T b x 4 - along T b x 0 := ray_equation T hc b x 0 hl
  simp only [slope, rhs, Pi.add_apply, Pi.neg_apply, eqn, viscousTerm, hv,
    h 4 (by omega), h 0 (by omega)]

/-- For each grid size L, once the higher harmonic is allowed, all on-grid
real velocities can agree while the two viscous slopes have opposite signs. -/
theorem alias_counterexample (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) {L : ℕ} (hL : 0 < L) (hz : ray (4 + 2 * L) ∈ T.K)
    {b ν : ℝ} (hn : 0 ≤ ν) (hb : 5 * ν < b) :
    let u := field T b (extended L (-1))
    let v := field T b (extended L 1)
    (∀ h r : ℂ, r ^ L = 1 → observe T hc hl hh L hz u h r = observe T hc hl hh L hz v h r) ∧
    0 < slope T ν ⟨ray 2, hl⟩ u ∧ slope T ν ⟨ray 2, hl⟩ v < 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h r hr
    rw [observe_value T hc hl hh hL, observe_value T hc hl hh hL, hr]
    simp
  · rw [extended_slope T hc hl hh hL, extended_slope T hc hl hh hL]
    constructor <;> linarith

/-- Half a grid step removes this particular cancellation. -/
theorem shifted_reading (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) {L : ℕ} (hL : 0 < L) (hz : ray (4 + 2 * L) ∈ T.K)
    (b y : ℝ) (h r : ℂ) (hr : r ^ L = -1) :
    observe T hc hl hh L hz (field T b (extended L y)) h r =
      site (Complex.I * b) 1 (2 * y) h r := by
  rw [observe_value T hc hl hh hL, hr]
  norm_num

/-- A half-step phase always exists on the unit circle. -/
theorem half_step {L : ℕ} (hL : 0 < L) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ r ^ L = -1 := by
  refine ⟨Complex.exp (((Real.pi / L : ℝ) : ℂ) * Complex.I),
    Complex.norm_exp_ofReal_mul_I _, ?_⟩
  have hn : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [← Complex.exp_nat_mul, ← mul_assoc, Complex.ofReal_div, Complex.ofReal_natCast,
    mul_div_cancel₀ _ hn, Complex.exp_pi_mul_I]

/-- At one displaced site with Y chosen to cancel the phase of the
fourth harmonic, the two previously aliased velocities differ by eight. -/
theorem reposition (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) {L : ℕ} (hL : 0 < L) (hz : ray (4 + 2 * L) ∈ T.K)
    (b : ℝ) :
    ∃ h r : ℂ, ‖h‖ = 1 ∧ ‖r‖ = 1 ∧ r ^ L = -1 ∧
      (observe T hc hl hh L hz (field T b (extended L 1)) h r).1 -
      (observe T hc hl hh L hz (field T b (extended L (-1))) h r).1 = 8 := by
  obtain ⟨r, hr, he⟩ := half_step hL
  have hn : r ≠ 0 := by intro h; simp [h] at hr
  refine ⟨(r ^ 2)⁻¹, r, by simp [hr], hr, he, ?_⟩
  rw [shifted_reading T hc hl hh hL hz b 1 _ _ he, shifted_reading T hc hl hh hL hz b (-1) _ _ he]
  have key : (r ^ 2)⁻¹ * (r * 1 + r ^ 2 * (2 * ((1 : ℝ) : ℂ))) -
      (r ^ 2)⁻¹ * (r * 1 + r ^ 2 * (2 * ((-1 : ℝ) : ℂ))) = 4 := by
    push_cast
    field_simp
    ring
  simp only [site, ← mul_sub, ← Complex.sub_re, key]
  norm_num

/-- For any fixed uniform grid there are two local Galerkin solution curves
(real and incompressible near time zero).
All initial on-grid readings agree. One offset reading separates the
states, and their low-mode energies move in opposite directions. -/
theorem sensing_and_motion (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) {L : ℕ} (hL : 0 < L) (hz : ray (4 + 2 * L) ∈ T.K)
    {b ν : ℝ} (hn : 0 ≤ ν) (hb : 5 * ν < b) :
    ∃ u v : ℝ → ModeField T, Solves T ν u ∧ Solves T ν v ∧
      u 0 = field T b (extended L (-1)) ∧ v 0 = field T b (extended L 1) ∧
      (∀ h r : ℂ, r ^ L = 1 →
        observe T hc hl hh L hz (u 0) h r = observe T hc hl hh L hz (v 0) h r) ∧
      (∃ h r : ℂ, ‖h‖ = 1 ∧ ‖r‖ = 1 ∧ r ^ L = -1 ∧
        (observe T hc hl hh L hz (v 0) h r).1 -
        (observe T hc hl hh L hz (u 0) h r).1 = 8) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        kinetic ⟨ray 2, hl⟩ (v t) < kinetic ⟨ray 2, hl⟩ (v 0) ∧
        kinetic ⟨ray 2, hl⟩ (u 0) < kinetic ⟨ray 2, hl⟩ (u t) := by
  obtain ⟨u, hu, eu⟩ := local_solution T ν (field T b (extended L (-1)))
    (solenoidal _ _ _) (real_field _ _ _)
  obtain ⟨v, hv, ev⟩ := local_solution T ν (field T b (extended L 1))
    (solenoidal _ _ _) (real_field _ _ _)
  obtain ⟨hm, hpos, hneg⟩ := alias_counterexample T hc hl hh hL hz hn hb
  refine ⟨u, v, eu, ev, hu, hv, ?_, ?_, ?_⟩
  · rw [hu, hv]
    exact hm
  · rw [hu, hv]
    exact reposition T hc hl hh hL hz b
  · have a := slope_derivative T ν ⟨ray 2, hl⟩ eu.self_of_nhds.2.2
    have c := slope_derivative T ν ⟨ray 2, hl⟩ ev.self_of_nhds.2.2
    rw [hu] at a
    rw [hv] at c
    filter_upwards [rises a hpos, rises c.neg (neg_pos.mpr hneg)] with t h₁ h₂
    exact ⟨neg_lt_neg_iff.mp h₂, h₁⟩

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.real_samples
#print axioms HilbertSpine.ShearSector.sampling_invariant
#print axioms HilbertSpine.ShearSector.sampling_exact
#print axioms HilbertSpine.ShearSector.extended_at
#print axioms HilbertSpine.ShearSector.observe_value
#print axioms HilbertSpine.ShearSector.extended_slope
#print axioms HilbertSpine.ShearSector.alias_counterexample
#print axioms HilbertSpine.ShearSector.shifted_reading
#print axioms HilbertSpine.ShearSector.half_step
#print axioms HilbertSpine.ShearSector.reposition
#print axioms HilbertSpine.ShearSector.sensing_and_motion
