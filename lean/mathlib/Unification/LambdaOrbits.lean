import Unification.LedgerOrbit
import Unification.EffectiveDimensionOrbits
import Unification.Cosmology

/-!
# Circular orbits with a positive cosmological constant

`LedgerOrbit.WeakFieldLimit` sets `Λ = 0`. This module drops that premise.

1. **The field with `Λ` (Section 1).** In `d ≥ 3` spatial dimensions, Einstein's equation in vacuum
   gives `R₀₀ = -2Λ / (d - 1)` (`ricci00_vacuum_lambda`). With the linearised identification
   `R₀₀ = Δ_r V` and the Gauss flux of a point mass, the radial field is
   `V'(r) = G_d M / r^(d-1) - (2Λ / (d (d - 1))) r` (`staticPatch_field`).
2. **Stability (Section 2).** For `U'(r) = k r^(1-d) - h r`, every circular orbit has
   `V_eff''(r) = (4 - d) k r^(-d) - 4 h` (`secondDeriv_at_circularOrbit_lambda`).
   For `d ≥ 1` and `k, h > 0`, a stable circular orbit exists if and only
   if `d < 4` (`exists_stable_iff_lt_four`). At `d = 4` the `Λ = 0` value is exactly zero, and any `h > 0`
   makes it strictly negative (`secondDeriv_at_circularOrbit_four`).
3. **Size of the stable region (Section 3).** At `d = 3` a circular orbit is stable if and only if
   `4 h r³ < k`. The attractive field vanishes at `h r³ = k`, so the stable region ends at
   `4^(-1/3)` of that radius. With `h = H²` for the de Sitter rate, the condition reads
   `4 c² Λ r³ < 3 k`.

The potential of `StaticPatchLimit` is per unit mass. The circular and stable radii of `vEff m L V`
depend on `L` and `m` only through `L² / m`, which is the squared angular momentum per unit mass of
a body of mass `m` with potential energy `m V`. `LambdaWitness` constructs a region with `Λ > 0`
that meets the premises.

The field is the linearised static one, so the statements concern radii well inside the
cosmological horizon. The outer edge of stable orbits in Schwarzschild–de Sitter spacetime is known
(Z. Stuchlík and S. Hledík, Phys. Rev. D 60, 044006, 1999). The dimension argument with `Λ = 0` is
Ehrenfest's (1917).
-/

noncomputable section

namespace Unification.LambdaOrbits

open Filter Topology Matrix
open Unification.Jacobson
open Unification.MeasuredSpacetime
open Unification.LedgerOrbit
open Unification.OrbitStability
open Unification.EffectiveDimensionOrbits

/-! ## Section 1: the static field of a point mass with `Λ` -/

/-- Einstein's equation with cosmological constant `Λ` at a point whose stress-energy has vanishing
diagonal gives `R₀₀ = -2Λ / (d - 1)` in `d + 1` spacetime dimensions, `d ≥ 3`, in a frame where the
metric is Minkowski's. -/
theorem ricci00_vacuum_lambda {d : ℕ} (hd : 3 ≤ d)
    {R T : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {Λ κ : ℝ}
    (hEin : R - ((1 / 2 : ℝ) * minkowskiTrace R) • minkowskiMatrix (d + 1) +
      Λ • minkowskiMatrix (d + 1) = κ • T)
    (hvac : ∀ i : Fin (d + 1), T i i = 0) :
    R 0 0 = -(2 * Λ / ((d : ℝ) - 1)) := by
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h0 := congrFun (congrFun hEin 0) 0
  have hdiag : ∀ i : Fin (d + 1), i ≠ 0 →
      R i i = (1 / 2 : ℝ) * minkowskiTrace R - Λ := by
    intro i hi
    have h := congrFun (congrFun hEin i) i
    simp [minkowskiMatrix, hvac i, hi] at h
    linarith
  simp [minkowskiMatrix, hvac 0] at h0
  have htr := minkowskiTrace_eq R
  rw [Finset.sum_congr rfl fun i hi => hdiag i (Finset.mem_erase.mp hi).1,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at htr
  simp only [Nat.add_sub_cancel] at htr
  rw [eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ hd1, div_eq_zero_iff]
  left
  nlinarith

/-- The coefficient `2Λ / (d (d - 1))` of the outward linear field. At `d = 3` it is `Λ / 3`.
It is used for `d ≥ 2`; Lean's division makes it zero at `d = 0` and `d = 1`. -/
def lambdaRate (d : ℕ) (Λ : ℝ) : ℝ := 2 * Λ / ((d : ℝ) * ((d : ℝ) - 1))

theorem lambdaRate_three (Λ : ℝ) : lambdaRate 3 Λ = Λ / 3 := by
  unfold lambdaRate; push_cast; ring

theorem lambdaRate_pos {d : ℕ} (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 0 < Λ) : 0 < lambdaRate d Λ := by
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have : 0 < (d : ℝ) - 1 := by linarith
  unfold lambdaRate; positivity

/-- At `d = 3` with `Λ > 0`, `c² · lambdaRate 3 Λ` is the square of the de Sitter rate of `Cosmology`. -/
theorem sq_mul_lambdaRate_three (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    pc.c ^ 2 * lambdaRate 3 Λ = (Cosmology.deSitterHubble pc Λ) ^ 2 := by
  rw [lambdaRate_three, Cosmology.deSitterHubble_sq pc hΛ]; ring

/-- Static weak field of a point mass in a region with cosmological constant `Λ`. The fields are
those of `LedgerOrbit.WeakFieldLimit` without `lambda_zero` and without a gauge at infinity. -/
structure StaticPatchLimit {X : Type*} (d : ℕ) (s : Geometry.Region X (d + 1))
    (ms : MeasurerField s) where
  /-- Unit-sphere area. -/
  unitSphereArea : ℝ
  unitSphereArea_pos : 0 < unitSphereArea
  /-- Mass of the source. -/
  sourceMass : ℝ
  sourceMass_pos : 0 < sourceMass
  /-- Radial chart outside the source. -/
  radialPoint : ℝ → X
  /-- Static potential. -/
  potential : ℝ → ℝ
  potential_differentiable : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ potential r
  /-- Vacuum outside the source. -/
  exterior_static_vacuum :
    ∀ r : ℝ, 0 < r → ∀ i : Fin (d + 1), s.T (radialPoint r) i i = 0
  /-- Linearised identification `R₀₀ = Δ_r V`. -/
  linearised_ricci00_eq_laplacian :
    ∀ r : ℝ, 0 < r →
      HasDerivAt (fun x : ℝ => sphereArea d unitSphereArea x * deriv potential x)
        (sphereArea d unitSphereArea r * s.R (radialPoint r) 0 0) r
  /-- Gauss flux of the point source. -/
  inner_gauss_flux :
    Tendsto (fun r : ℝ => sphereArea d unitSphereArea r * deriv potential r)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (unitSphereArea * newtonGd d unitSphereArea ms.ħ ms.η * sourceMass))

/-- Every `WeakFieldLimit` is a `StaticPatchLimit`. -/
def ofWeakFieldLimit {X : Type*} {d : ℕ} {s : Geometry.Region X (d + 1)}
    {ms : MeasurerField s} (wf : WeakFieldLimit d s ms) : StaticPatchLimit d s ms where
  unitSphereArea := wf.unitSphereArea
  unitSphereArea_pos := wf.unitSphereArea_pos
  sourceMass := wf.sourceMass
  sourceMass_pos := wf.sourceMass_pos
  radialPoint := wf.radialPoint
  potential := wf.potential
  potential_differentiable := wf.potential_differentiable
  exterior_static_vacuum := wf.exterior_static_vacuum
  linearised_ricci00_eq_laplacian := wf.linearised_ricci00_eq_laplacian
  inner_gauss_flux := wf.inner_gauss_flux

/-- The coupling `G_d M` of the source. -/
def StaticPatchLimit.coupling {X : Type*} {d : ℕ} {s : Geometry.Region X (d + 1)}
    {ms : MeasurerField s} (sp : StaticPatchLimit d s ms) : ℝ :=
  newtonGd d sp.unitSphereArea ms.ħ ms.η * sp.sourceMass

theorem StaticPatchLimit.coupling_pos {X : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s} (sp : StaticPatchLimit d s ms) :
    0 < sp.coupling :=
  mul_pos (newtonGd_pos hd sp.unitSphereArea_pos ms.ħ_pos ms.η_pos) sp.sourceMass_pos

/-- A radial potential with an inverse-power attraction and an outward linear term:
`U'(r) = k r^(1-d) - h r`. At `h = 0` this is `OrbitStability.HasGaussLaw`. -/
def HasLambdaLaw (d : ℕ) (k h : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → HasDerivAt U (k * r ^ (1 - (d : ℝ)) - h * r) r

theorem hasLambdaLaw_zero_iff (d : ℕ) (k : ℝ) (U : ℝ → ℝ) :
    HasLambdaLaw d k 0 U ↔ HasGaussLaw d k U := by
  simp [HasLambdaLaw, HasGaussLaw]

/-- **The `Λ` field derived from Einstein's equation.** Under the static vacuum and linearisation
premises of `StaticPatchLimit`, with `d ≥ 3`, Einstein's equation with constant `Λ` gives
`V'(r) = G_d M r^(1-d) - (2Λ / (d (d - 1))) r` for every `r > 0`. -/
theorem staticPatch_field {X : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s} (sp : StaticPatchLimit d s ms) {Λ : ℝ}
    (hEin : ∀ x : X,
      s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix (d + 1) +
        Λ • minkowskiMatrix (d + 1) = (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x) :
    HasLambdaLaw d sp.coupling (lambdaRate d Λ) sp.potential := by
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hA := sp.unitSphereArea_pos
  set A := sp.unitSphereArea with hAdef
  let F : ℝ → ℝ := fun x => sphereArea d A x * deriv sp.potential x + A * lambdaRate d Λ * x ^ (d : ℝ)
  have hF : ∀ r : ℝ, 0 < r → HasDerivAt F 0 r := by
    intro r hr
    have h1 := sp.linearised_ricci00_eq_laplacian r hr
    rw [ricci00_vacuum_lambda hd (hEin (sp.radialPoint r)) (sp.exterior_static_vacuum r hr)] at h1
    have h2 := (Real.hasDerivAt_rpow_const (x := r) (p := (d : ℝ)) (Or.inl hr.ne')).const_mul
      (A * lambdaRate d Λ)
    convert h1.add h2 using 1
    simp only [sphereArea, lambdaRate, ← hAdef]
    field_simp
    ring
  have hconst : ∀ x r : ℝ, 0 < x → 0 < r → F x = F r := fun x r hx hr =>
    (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy => (hF y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hF y hy).deriv) hx hr
  have hlim : Tendsto F (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (A * sp.coupling)) := by
    have hp : Tendsto (fun x : ℝ => x ^ (d : ℝ)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (d : ℝ) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow hd0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := sp.inner_gauss_flux.add (hp.const_mul (A * lambdaRate d Λ))
    simpa [F, StaticPatchLimit.coupling, mul_assoc] using this
  intro r hr
  have hFr : F r = A * sp.coupling := by
    have hEv : F =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] fun _ => F r := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hconst x r hx hr
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hEv.symm) hlim
  have hderiv : deriv sp.potential r =
      sp.coupling * r ^ (1 - (d : ℝ)) - lambdaRate d Λ * r := by
    have hp : 0 < r ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos hr _
    have hinv : r ^ (1 - (d : ℝ)) = (r ^ ((d : ℝ) - 1))⁻¹ := by
      rw [← Real.rpow_neg hr.le]; congr 1; ring
    have hsplit : r ^ (d : ℝ) = r ^ ((d : ℝ) - 1) * r := by
      rw [← Real.rpow_add_one hr.ne']; congr 1; ring
    simp only [F, sphereArea, hsplit] at hFr
    have hFr' : A * (r ^ ((d : ℝ) - 1) * (deriv sp.potential r + lambdaRate d Λ * r)) =
        A * sp.coupling := by linarith
    have h3 := mul_left_cancel₀ hA.ne' hFr'
    rw [hinv, ← h3]
    field_simp
    ring
  rw [← hderiv]
  exact (sp.potential_differentiable r hr).hasDerivAt

private lemma hasDerivAt_canonicalPotential {d : ℕ} (hd : 3 ≤ d) (G M h : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => ledgerPotentialFormula d G M x - h / 2 * x ^ 2)
      (radialField d G M r - h * r) r := by
  refine ((hasDerivAt_ledgerPotentialFormula hd hr).sub
    ((hasDerivAt_pow 2 r).const_mul (h / 2))).congr_deriv ?_
  norm_num; ring

private lemma flux_canonicalPotential {d : ℕ} (hd : 3 ≤ d) (A G M h : ℝ) {r : ℝ} (hr : 0 < r) :
    sphereArea d A r * deriv (fun x : ℝ => ledgerPotentialFormula d G M x - h / 2 * x ^ 2) r =
      A * G * M - A * h * r ^ (d : ℝ) := by
  rw [(hasDerivAt_canonicalPotential hd G M h hr).deriv]
  have hp : r ^ ((d : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hsplit : r ^ (d : ℝ) = r ^ ((d : ℝ) - 1) * r := by
    rw [← Real.rpow_add_one hr.ne']; congr 1; ring
  unfold sphereArea radialField
  rw [hsplit]
  field_simp

/-- **A potential that meets the premises.** Let `d ≥ 3` and `A, M > 0`, and let a region satisfy
Einstein's equation with constant `Λ`, with vanishing diagonal stress-energy along `radialPoint`.
Then the potential `-G_d M r^(2-d) / (d - 2) - (Λ / (d (d - 1))) r²` satisfies the premises of
`StaticPatchLimit`. The potential is given by this formula, not computed from the region's metric. -/
def canonicalStaticPatch {X : Type*} {d : ℕ} (hd : 3 ≤ d)
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s) {Λ : ℝ}
    (hEin : ∀ x : X,
      s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix (d + 1) +
        Λ • minkowskiMatrix (d + 1) = (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x)
    (A M : ℝ) (hA : 0 < A) (hM : 0 < M) (radialPoint : ℝ → X)
    (hVac : ∀ r : ℝ, 0 < r → ∀ i : Fin (d + 1), s.T (radialPoint r) i i = 0) :
    StaticPatchLimit d s ms where
  unitSphereArea := A
  unitSphereArea_pos := hA
  sourceMass := M
  sourceMass_pos := hM
  radialPoint := radialPoint
  potential := fun x => ledgerPotentialFormula d (newtonGd d A ms.ħ ms.η) M x -
    lambdaRate d Λ / 2 * x ^ 2
  potential_differentiable r hr :=
    (hasDerivAt_canonicalPotential hd (newtonGd d A ms.ħ ms.η) M (lambdaRate d Λ)
      hr).differentiableAt
  exterior_static_vacuum := hVac
  linearised_ricci00_eq_laplacian r hr := by
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    rw [ricci00_vacuum_lambda hd (hEin (radialPoint r)) (hVac r hr)]
    have hEv := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun x hx =>
      flux_canonicalPotential hd A (newtonGd d A ms.ħ ms.η) M (lambdaRate d Λ) hx
    refine HasDerivAt.congr_of_eventuallyEq ?_ hEv
    refine (((Real.hasDerivAt_rpow_const (x := r) (p := (d : ℝ))
      (Or.inl hr.ne')).const_mul (A * lambdaRate d Λ)).const_sub
        (A * newtonGd d A ms.ħ ms.η * M)).congr_deriv ?_
    unfold sphereArea lambdaRate
    field_simp
  inner_gauss_flux := by
    have hd0 : (d : ℝ) ≠ 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hp : Tendsto (fun x : ℝ => x ^ (d : ℝ)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (d : ℝ) (Or.inr (Nat.cast_nonneg d))).tendsto
      rw [Real.zero_rpow hd0] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h := (hp.const_mul (A * lambdaRate d Λ)).const_sub (A * newtonGd d A ms.ħ ms.η * M)
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (flux_canonicalPotential hd A (newtonGd d A ms.ħ ms.η) M (lambdaRate d Λ) hx).symm

/-! ## Section 2: stability of circular orbits -/

private lemma hasDerivAt_lambdaForce (d : ℕ) (k h : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => k * x ^ (1 - (d : ℝ)) - h * x)
      (k * (1 - (d : ℝ)) * r ^ (-(d : ℝ)) - h) r := by
  have h1 := (Real.hasDerivAt_rpow_const (x := r) (p := 1 - (d : ℝ)) (Or.inl hr.ne')).const_mul k
  have h2 := (hasDerivAt_id r).const_mul h
  refine (h1.sub h2).congr_deriv ?_
  rw [show 1 - (d : ℝ) - 1 = -(d : ℝ) by ring]
  ring

/-- **Radial curvature at a circular orbit with `Λ`:** `V_eff''(r) = (4 - d) k r^(-d) - 4 h`. -/
theorem secondDeriv_at_circularOrbit_lambda {d : ℕ} {m k h L r : ℝ} {U : ℝ → ℝ}
    (hU : HasLambdaLaw d k h U) (hm : 0 < m) (hcirc : IsCircularOrbit m L U r) :
    deriv (deriv (vEff m L U)) r = (4 - (d : ℝ)) * k * r ^ (-(d : ℝ)) - 4 * h := by
  obtain ⟨hr, hbal⟩ := (isCircularOrbit_general_iff hU hm).mp hcirc
  rw [(hasDerivAt_deriv_vEff_general hU (hasDerivAt_lambdaForce d k h hr) hm hr).deriv]
  have hr4 : r ^ (-4 : ℝ) = (r ^ (4 : ℕ))⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  have hp : r ^ (1 - (d : ℝ)) = r * r ^ (-(d : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  rw [hr4, show 3 * L ^ 2 / m = 3 * (L ^ 2 / m) by ring, hbal, hp]
  field_simp
  ring

/-- **Stability criterion:** a circular orbit is stable if and only if `4 h r^d < (4 - d) k`. -/
theorem stable_iff_lambda {d : ℕ} {m k h L r : ℝ} {U : ℝ → ℝ}
    (hU : HasLambdaLaw d k h U) (hm : 0 < m) (hcirc : IsCircularOrbit m L U r) :
    IsStableCircularOrbit m L U r ↔ 4 * h * r ^ d < (4 - (d : ℝ)) * k := by
  have hr := hcirc.1
  have hp : 0 < r ^ d := pow_pos hr d
  unfold IsStableCircularOrbit
  rw [and_iff_right hcirc, secondDeriv_at_circularOrbit_lambda hU hm hcirc, Real.rpow_neg hr.le,
    Real.rpow_natCast, ← div_eq_mul_inv, sub_pos, lt_div_iff₀ hp]

/-- **No stable circular orbit in four or more dimensions with `h > 0`.** Every circular orbit has
strictly negative radial curvature. The case `d = 4` is included. -/
theorem unstable_of_four_le {d : ℕ} (hd : 4 ≤ d) {m k h L r : ℝ} {U : ℝ → ℝ}
    (hU : HasLambdaLaw d k h U) (hm : 0 < m) (hk : 0 < k) (hh : 0 < h)
    (hcirc : IsCircularOrbit m L U r) :
    deriv (deriv (vEff m L U)) r < 0 := by
  rw [secondDeriv_at_circularOrbit_lambda hU hm hcirc]
  have hd_r : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp := Real.rpow_pos_of_pos hcirc.1 (-(d : ℝ))
  have : (4 - (d : ℝ)) * k * r ^ (-(d : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hk.le) hp.le
  linarith

/-- **The marginal case.** In four dimensions a circular orbit has `V_eff'' = -4 h`. This is zero at
`h = 0` and negative for every `h > 0`. -/
theorem secondDeriv_at_circularOrbit_four {m k h L r : ℝ} {U : ℝ → ℝ}
    (hU : HasLambdaLaw 4 k h U) (hm : 0 < m) (hcirc : IsCircularOrbit m L U r) :
    deriv (deriv (vEff m L U)) r = -(4 * h) := by
  rw [secondDeriv_at_circularOrbit_lambda hU hm hcirc]
  push_cast; ring

/-- For `m, k, r > 0` and any `d` and `h`, a radius with `4 h r^d < (4 - d) k` carries a stable
circular orbit for some angular momentum `L > 0`. -/
theorem exists_stable_orbit {d : ℕ} {m k h r : ℝ} {U : ℝ → ℝ}
    (hU : HasLambdaLaw d k h U) (hm : 0 < m) (hk : 0 < k) (hr : 0 < r)
    (hwin : 4 * h * r ^ d < (4 - (d : ℝ)) * k) :
    ∃ L : ℝ, 0 < L ∧ IsStableCircularOrbit m L U r := by
  have hp : 0 < r ^ d := pow_pos hr d
  have hF : 0 < k * r ^ (1 - (d : ℝ)) - h * r := by
    have hsplit : r ^ (1 - (d : ℝ)) = r / r ^ d := by
      rw [Real.rpow_sub hr, Real.rpow_one, Real.rpow_natCast]
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hlt : h * r ^ d < k := by nlinarith [mul_nonneg hd0 hk.le]
    rw [hsplit, show k * (r / r ^ d) - h * r = r * ((k - h * r ^ d) / r ^ d) by field_simp]
    exact mul_pos hr (div_pos (by linarith) hp)
  obtain ⟨L, hL, hcirc⟩ := exists_angularMomentum_for_circularOrbit hU hm hr hF
  exact ⟨L, hL, (stable_iff_lambda hU hm hcirc).mpr hwin⟩

/-- **Dimension test with positive `Λ`:** for `1 ≤ d` and `k, h > 0`, a stable circular orbit
exists for some angular momentum and radius if and only if `d < 4`. -/
theorem exists_stable_iff_lt_four {d : ℕ} (hd1 : 1 ≤ d) {m k h : ℝ} {U : ℝ → ℝ}
    (hU : HasLambdaLaw d k h U) (hm : 0 < m) (hk : 0 < k) (hh : 0 < h) :
    (∃ L r : ℝ, IsStableCircularOrbit m L U r) ↔ d < 4 := by
  constructor
  · rintro ⟨L, r, hcirc, hpos⟩
    by_contra hd
    exact absurd hpos (not_lt.mpr (unstable_of_four_le (not_lt.mp hd) hU hm hk hh hcirc).le)
  · intro hd
    have hd_r : (d : ℝ) < 4 := by exact_mod_cast hd
    have hrhs : 0 < (4 - (d : ℝ)) * k := mul_pos (by linarith) hk
    have hlim : Tendsto (fun r : ℝ => 4 * h * r ^ d) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun r : ℝ => 4 * h * r ^ d := by fun_prop
      simpa [zero_pow (by omega : d ≠ 0)] using hc.tendsto 0
    have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), 4 * h * r ^ d < (4 - (d : ℝ)) * k :=
      (hlim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hrhs)
    obtain ⟨r, hwin, hr⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨L, _, hst⟩ := exists_stable_orbit hU hm hk hr hwin
    exact ⟨L, r, hst⟩

/-- **Three dimensions from Einstein's equation with `Λ > 0`.** For a point mass in `d ≥ 3` spatial
dimensions, under the static vacuum and linearisation premises of `StaticPatchLimit`, the derived
potential admits a stable circular orbit if and only if `d = 3`. -/
theorem staticPatch_stable_iff_three {X : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s} (sp : StaticPatchLimit d s ms) {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hEin : ∀ x : X,
      s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix (d + 1) +
        Λ • minkowskiMatrix (d + 1) = (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x)
    {m : ℝ} (hm : 0 < m) :
    (∃ L r : ℝ, IsStableCircularOrbit m L sp.potential r) ↔ d = 3 := by
  rw [exists_stable_iff_lt_four (by omega) (staticPatch_field hd sp hEin) hm (sp.coupling_pos hd)
    (lambdaRate_pos hd hΛ)]
  omega

/-- With `m, k, h > 0`, summable return probabilities of the simple random walk on `ℤ^d`
(`RecordEscapes d`) together with a stable circular orbit hold if and only if `d = 3`. Calling the
walk a record is a reading. -/
theorem escapes_and_stable_iff_three {d : ℕ} {m k h : ℝ} {U : ℝ → ℝ}
    (hU : HasLambdaLaw d k h U) (hm : 0 < m) (hk : 0 < k) (hh : 0 < h) :
    (RecordEscapes d ∧ ∃ L r : ℝ, IsStableCircularOrbit m L U r) ↔ d = 3 := by
  rw [recordEscapes_iff]
  constructor
  · rintro ⟨h3, hst⟩
    have := (exists_stable_iff_lt_four (by omega) hU hm hk hh).mp hst
    omega
  · intro h3
    exact ⟨h3.ge, (exists_stable_iff_lt_four (by omega) hU hm hk hh).mpr (by omega)⟩

/-! ## Section 3: the size of the stable region in three dimensions -/

/-- In three dimensions a circular orbit is stable if and only if `4 h r³ < k`. -/
theorem stable_iff_three {m k h L r : ℝ} {U : ℝ → ℝ}
    (hU : HasLambdaLaw 3 k h U) (hm : 0 < m) (hcirc : IsCircularOrbit m L U r) :
    IsStableCircularOrbit m L U r ↔ 4 * h * r ^ 3 < k := by
  rw [stable_iff_lambda hU hm hcirc]
  norm_num

/-- In three dimensions the field `k r^(-2) - h r` is attractive if and only if `h r³ < k`. The
stability condition `4 h r³ < k` is the same condition at `4 r³`. -/
theorem attractive_iff_three {k h r : ℝ} (hr : 0 < r) :
    0 < k * r ^ (1 - ((3 : ℕ) : ℝ)) - h * r ↔ h * r ^ 3 < k := by
  have hp : r ^ (1 - ((3 : ℕ) : ℝ)) = (r ^ 2)⁻¹ := by
    rw [show 1 - ((3 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le,
      Real.rpow_natCast]
  rw [hp, sub_pos, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
  constructor <;> intro h1 <;> linarith [show h * r * r ^ 2 = h * r ^ 3 by ring]

/-- With `h = H²` for the de Sitter rate `H = c √(Λ/3)`, the stability condition in three
dimensions is `4 c² Λ r³ < 3 k`. For a point mass and a potential per unit mass, `k = G M`. -/
theorem stable_iff_deSitter (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ)
    {m k L r : ℝ} {U : ℝ → ℝ}
    (hU : HasLambdaLaw 3 k ((Cosmology.deSitterHubble pc Λ) ^ 2) U) (hm : 0 < m)
    (hcirc : IsCircularOrbit m L U r) :
    IsStableCircularOrbit m L U r ↔ 4 * pc.c ^ 2 * Λ * r ^ 3 < 3 * k := by
  rw [stable_iff_three hU hm hcirc, Cosmology.deSitterHubble_sq pc hΛ]
  constructor <;> intro h1 <;> linarith

end Unification.LambdaOrbits

#print axioms Unification.LambdaOrbits.ricci00_vacuum_lambda
#print axioms Unification.LambdaOrbits.lambdaRate_three
#print axioms Unification.LambdaOrbits.lambdaRate_pos
#print axioms Unification.LambdaOrbits.sq_mul_lambdaRate_three
#print axioms Unification.LambdaOrbits.StaticPatchLimit.coupling_pos
#print axioms Unification.LambdaOrbits.hasLambdaLaw_zero_iff
#print axioms Unification.LambdaOrbits.staticPatch_field
#print axioms Unification.LambdaOrbits.canonicalStaticPatch
#print axioms Unification.LambdaOrbits.secondDeriv_at_circularOrbit_lambda
#print axioms Unification.LambdaOrbits.stable_iff_lambda
#print axioms Unification.LambdaOrbits.unstable_of_four_le
#print axioms Unification.LambdaOrbits.secondDeriv_at_circularOrbit_four
#print axioms Unification.LambdaOrbits.exists_stable_orbit
#print axioms Unification.LambdaOrbits.exists_stable_iff_lt_four
#print axioms Unification.LambdaOrbits.staticPatch_stable_iff_three
#print axioms Unification.LambdaOrbits.escapes_and_stable_iff_three
#print axioms Unification.LambdaOrbits.stable_iff_three
#print axioms Unification.LambdaOrbits.attractive_iff_three
#print axioms Unification.LambdaOrbits.stable_iff_deSitter
