/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Copyright (c) 2026 Philippe Kevorkian. All rights reserved.
Copyright (c) 2026 Jinzheng Li. All rights reserved.
Released under Apache 2.0 license, reproduced in Bridges/PHYSLIB.md.
Authors: Samyak Rai, Matteo Cipollina, Luis Gabriel C. Bariuan, Joseph Tooby-Smith,
  Philippe Kevorkian, Jinzheng Li
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Unification.Physlib.Bridges
import Unification.KerrNewman
import Unification.Cosmology

/-!
# Port of Physlib's causal cones, twin paradox, Schwarzschild junction and FLRW cosmology

Provenance (ported):
* `Physlib/Relativity/Causality/Basic.lean`, `TimeLike.lean`, `LightLike.lean`,
  `CausallyFollows.lean` — `CausalCharacter`, `causalCharacter`, `causalCharacter_invariant`,
  `interiorFutureLightCone`, `lightConeBoundary`, `futureLightConeBoundary`, `causallyFollows`,
  `causallyFollows_zero_iff`, `sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows`,
  `sqrt_add_sqrt_le_sqrt_add_of_causallyFollows`, `minkowskiProduct_eq_iff_of_causallyFollows`,
  `sqrt_add_eq_iff_of_causallyFollows`;
* `Physlib/Relativity/Special/ProperTime.lean` and `TwinParadox/Basic.lean` — `properTime`,
  `properTime_pos_ofTimeLike`, `properTime_zero_ofLightLike`, `properTime_zero_ofSpaceLike`,
  `InstantaneousTwinParadox`, `ageGap`, `ageGap_eq`, `ageGap_nonneg`, `ageGap_eq_zero_iff`;
* `PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean` —
  `IncompressibleSphere`, `rs`, `chia`, `cosChia`, `rs_div_Ra`, `rs_lt_Ra`, `pressure`,
  `pressure_chia`, `pressure_zero_pos_iff`, `one_third_lt_cosChia_iff_rs`, `gttIn`, `grrIn`,
  `gttOut`, `grrOut`, `gttIn_Ra`, `grrIn_Ra`, `gttGlue`, `gttGlue_hasDerivAt`, `grrGlue`,
  `grrGlue_continuousAt`, `grrGlue_not_differentiableAt`;
* `Physlib/Relativity/SpeedOfLight.lean` and `Physlib/Cosmology/FLRW/{Basic,MatterContent,DeSitter}.lean` —
  `SpeedOfLight`, `SpatialGeometry`, `SpatialGeometry.curvature`, `FLRW`, `CosmicFluid`,
  `cosmologicalConstantDensity`, `cosmologicalConstantPressure`, `FirstOrderFriedmann`,
  `SecondOrderFriedmann`, `hubbleConstant`, `decelerationParameter`, `deriv_hubbleConstant`,
  `scaleFactor_le_tangent`, `lt_of_mem_I_of_decelerating`, `FriedmannSolution`,
  `ContinuityEquation`, `deriv_firstOrderFriedmann`, `continuityEquation_of_friedmann`,
  `secondOrderFriedmann_of_continuityEquation`, `FriedmannSolution.continuityEquation`,
  `EquationOfState`, `density_scaling`, `density_scaling_dust`, `density_scaling_radiation`,
  `density_scaling_vacuum`, `deSitterScaleFactor`, `deSitterScaleFactor_firstOrderFriedmann`,
  `deSitterScaleFactor_secondOrderFriedmann`, `hubbleConstant_deSitterScaleFactor`,
  `decelerationParameter_deSitterScaleFactor`, `FLRW.deSitter`, `FLRW.friedmannSolution_deSitter`.

Upstream: https://github.com/leanprover-community/physlib, commit
`1b49d81f276190985bdbfa272af364e2db43965d` (3 December 2026), Lean `v4.36.0`, Mathlib `v4.36.0`.
Adapted to Lean `v4.34.1` and Mathlib commit `d13f23b7`.

Adaptations:
* every declaration lives under `Unification.Physlib`;
* spacetime vectors use the coordinate carrier `Fin 1 ⊕ Fin d → ℝ` of `Unification.Physlib.Lorentz`
  with `minkowskiProduct` (signature `(+,-,…,-)`);
* cosmic time in `FLRW` uses `ℝ` directly (`deriv` in place of `Physlib.Time.deriv`);
* the final section bridges causal character and proper time to `Simultaneity`, Schwarzschild
  exterior `gttOut` to `BlackHole.redshift` and `KerrNewman.blStaticFactor` / `outerHorizon`, and
  Physlib's `ContinuityEquation`, `FriedmannSolution` and `deSitterScaleFactor` to
  `Unification.Cosmology.ConservedFLRW`, `deSitterHubble` and `deSitterRadius`.
-/

namespace Unification.Physlib

open Matrix Filter Set
open scoped Topology BigOperators RealInnerProductSpace

/-! ## A. Special-relativity causality, proper time and the twin paradox -/

/-- Causal character of a Minkowski vector (`(+,-,…,-)` signature).
Upstream: `Lorentz.Vector.CausalCharacter`. -/
inductive CausalCharacter where
  | timeLike
  | lightLike
  | spaceLike
  deriving DecidableEq

namespace Causality

/-- Time coordinate `u (Sum.inl 0)`. Upstream: `Lorentz.Vector.timeComponent`. -/
def timeComponent {d : ℕ} (u : Fin 1 ⊕ Fin d → ℝ) : ℝ := u (Sum.inl 0)

/-- Spatial part in `EuclideanSpace ℝ (Fin d)`. Upstream: `Lorentz.Vector.spatialPart`. -/
noncomputable def spatialPart {d : ℕ} (u : Fin 1 ⊕ Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => u (Sum.inr i))

lemma minkowskiProduct_eq_timeComponent_spatialPart {d : ℕ} (u v : Fin 1 ⊕ Fin d → ℝ) :
    minkowskiProduct u v =
      timeComponent u * timeComponent v - ⟪spatialPart u, spatialPart v⟫ := by
  rw [minkowskiProduct_toCoord]
  unfold timeComponent spatialPart
  rw [PiLp.inner_apply]
  simp [mul_comm]

lemma minkowskiProduct_self_eq_sq_sub {d : ℕ} (u : Fin 1 ⊕ Fin d → ℝ) :
    minkowskiProduct u u = (timeComponent u) ^ 2 - ‖spatialPart u‖ ^ 2 := by
  rw [minkowskiProduct_eq_timeComponent_spatialPart, real_inner_self_eq_norm_sq]
  ring

lemma minkowskiProduct_symm {d : ℕ} (u v : Fin 1 ⊕ Fin d → ℝ) :
    minkowskiProduct u v = minkowskiProduct v u := by
  simp only [minkowskiProduct_toCoord, mul_comm]

lemma minkowskiProduct_smul_left {d : ℕ} (r : ℝ) (u v : Fin 1 ⊕ Fin d → ℝ) :
    minkowskiProduct (r • u) v = r * minkowskiProduct u v := by
  simp [minkowskiProduct, smul_dotProduct]

lemma minkowskiProduct_smul_right {d : ℕ} (r : ℝ) (u v : Fin 1 ⊕ Fin d → ℝ) :
    minkowskiProduct u (r • v) = r * minkowskiProduct u v := by
  simp [minkowskiProduct, mulVec_smul, dotProduct_smul]

lemma minkowskiProduct_add_self {d : ℕ} (u v : Fin 1 ⊕ Fin d → ℝ) :
    minkowskiProduct (u + v) (u + v) =
      minkowskiProduct u u + 2 * minkowskiProduct u v + minkowskiProduct v v := by
  simp only [minkowskiProduct_toCoord, Pi.add_apply]
  have hsum : (∑ i, (u (Sum.inr i) + v (Sum.inr i)) * (u (Sum.inr i) + v (Sum.inr i))) =
      (∑ i, u (Sum.inr i) * u (Sum.inr i)) +
        2 * (∑ i, u (Sum.inr i) * v (Sum.inr i)) +
        (∑ i, v (Sum.inr i) * v (Sum.inr i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  ring

/-- Every matrix in `LorentzGroup d` preserves `minkowskiProduct`. -/
theorem minkowskiProduct_mulVec_lorentzGroup {d : ℕ}
    {Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ} (hΛ : Λ ∈ LorentzGroup d)
    (p q : Fin 1 ⊕ Fin d → ℝ) :
    minkowskiProduct (Λ *ᵥ p) (Λ *ᵥ q) = minkowskiProduct p q := by
  have hpres := LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self.mp hΛ
  unfold minkowskiProduct
  calc (Λ *ᵥ p) ⬝ᵥ (minkowskiMatrix *ᵥ (Λ *ᵥ q))
      = ((Λ *ᵥ p) ᵥ* minkowskiMatrix) ⬝ᵥ (Λ *ᵥ q) := dotProduct_mulVec _ _ _
    _ = (((Λ *ᵥ p) ᵥ* minkowskiMatrix) ᵥ* Λ) ⬝ᵥ q := dotProduct_mulVec _ _ _
    _ = (((p ᵥ* Λᵀ) ᵥ* minkowskiMatrix) ᵥ* Λ) ⬝ᵥ q := by rw [← vecMul_transpose]
    _ = (p ᵥ* (Λᵀ * minkowskiMatrix * Λ)) ⬝ᵥ q := by
        rw [vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc]
    _ = (p ᵥ* minkowskiMatrix) ⬝ᵥ q := by rw [hpres]
    _ = p ⬝ᵥ (minkowskiMatrix *ᵥ q) := (dotProduct_mulVec _ _ _).symm

/-- Causal classification of a vector. Upstream: `Lorentz.Vector.causalCharacter`. -/
noncomputable def causalCharacter {d : ℕ} (p : Fin 1 ⊕ Fin d → ℝ) : CausalCharacter :=
  open Classical in
  if 0 < minkowskiProduct p p then .timeLike
  else if minkowskiProduct p p = 0 then .lightLike
  else .spaceLike

lemma timeLike_iff_norm_sq_pos {d : ℕ} (p : Fin 1 ⊕ Fin d → ℝ) :
    causalCharacter p = .timeLike ↔ 0 < minkowskiProduct p p := by
  unfold causalCharacter
  split_ifs with h1 h2 <;> simp [h1]

lemma lightLike_iff_norm_sq_zero {d : ℕ} (p : Fin 1 ⊕ Fin d → ℝ) :
    causalCharacter p = .lightLike ↔ minkowskiProduct p p = 0 := by
  unfold causalCharacter
  split_ifs with h1 h2
  · simp [h1.ne']
  · simp [h2]
  · simp [h2]

lemma spaceLike_iff_norm_sq_neg {d : ℕ} (p : Fin 1 ⊕ Fin d → ℝ) :
    causalCharacter p = .spaceLike ↔ minkowskiProduct p p < 0 := by
  unfold causalCharacter
  split_ifs with h1 h2
  · simp [not_lt_of_gt h1]
  · simp [h2]
  · simp [lt_of_le_of_ne (le_of_not_gt h1) h2]

/-- Lorentz transformations preserve causal character.
Upstream: `Lorentz.Vector.causalCharacter_invariant`. -/
theorem causalCharacter_invariant {d : ℕ} (p : Fin 1 ⊕ Fin d → ℝ)
    {Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ} (hΛ : Λ ∈ LorentzGroup d) :
    causalCharacter (Λ *ᵥ p) = causalCharacter p := by
  unfold causalCharacter
  rw [minkowskiProduct_mulVec_lorentzGroup hΛ]

/-- Interior of the future light cone of `p`. Upstream: `interiorFutureLightCone`. -/
def interiorFutureLightCone {d : ℕ} (p : Fin 1 ⊕ Fin d → ℝ) : Set (Fin 1 ⊕ Fin d → ℝ) :=
  {q | causalCharacter (q - p) = .timeLike ∧ 0 < timeComponent (q - p)}

/-- Future light-cone boundary of `p`. Upstream: `futureLightConeBoundary`. -/
def futureLightConeBoundary {d : ℕ} (p : Fin 1 ⊕ Fin d → ℝ) : Set (Fin 1 ⊕ Fin d → ℝ) :=
  {q | causalCharacter (q - p) = .lightLike ∧ 0 ≤ timeComponent (q - p)}

/-- `q` causally follows `p` (`q` lies in or on the future light cone of `p`).
Upstream: `Lorentz.Vector.causallyFollows`. -/
def causallyFollows {d : ℕ} (p q : Fin 1 ⊕ Fin d → ℝ) : Prop :=
  q ∈ interiorFutureLightCone p ∨ q ∈ futureLightConeBoundary p

/-- Upstream: `Lorentz.Vector.causallyFollows_zero_iff`. -/
theorem causallyFollows_zero_iff {d : ℕ} {u : Fin 1 ⊕ Fin d → ℝ} :
    causallyFollows 0 u ↔ 0 ≤ minkowskiProduct u u ∧ 0 ≤ timeComponent u := by
  change (causalCharacter (u - 0) = .timeLike ∧ 0 < timeComponent (u - 0)) ∨
      (causalCharacter (u - 0) = .lightLike ∧ 0 ≤ timeComponent (u - 0)) ↔ _
  simp only [sub_zero, timeLike_iff_norm_sq_pos, lightLike_iff_norm_sq_zero]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1.le, h2.le⟩
    · exact ⟨h1.ge, h2⟩
  · rintro ⟨h1, h2⟩
    rcases h1.lt_or_eq with h1 | h1
    · left
      refine ⟨h1, lt_of_le_of_ne h2 fun h0 => ?_⟩
      rw [minkowskiProduct_self_eq_sq_sub, ← h0] at h1
      nlinarith [sq_nonneg ‖spatialPart u‖]
    · exact Or.inr ⟨h1.symm, h2⟩

lemma causallyFollows_zero_sub {d : ℕ} {p q : Fin 1 ⊕ Fin d → ℝ} (h : causallyFollows p q) :
    causallyFollows 0 (q - p) := by
  simpa [causallyFollows, interiorFutureLightCone, futureLightConeBoundary] using h

/-- Upstream: `norm_spatialPart_le_timeComponent_of_causallyFollows`. -/
lemma norm_spatialPart_le_timeComponent_of_causallyFollows {d : ℕ} {u : Fin 1 ⊕ Fin d → ℝ}
    (hu : causallyFollows 0 u) : ‖spatialPart u‖ ≤ timeComponent u := by
  obtain ⟨h1, _⟩ := causallyFollows_zero_iff.mp hu
  rw [minkowskiProduct_self_eq_sq_sub] at h1
  nlinarith [norm_nonneg (spatialPart u)]

/-- Reverse Cauchy–Schwarz inequality on the future causal cone:
`√⟪u, u⟫ₘ * √⟪v, v⟫ₘ ≤ ⟪u, v⟫ₘ`.
Upstream: `Lorentz.Vector.sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows`. -/
theorem sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows {d : ℕ}
    {u v : Fin 1 ⊕ Fin d → ℝ} (hu : causallyFollows 0 u) (hv : causallyFollows 0 v) :
    Real.sqrt (minkowskiProduct u u) * Real.sqrt (minkowskiProduct v v) ≤
      minkowskiProduct u v := by
  have hu' := norm_spatialPart_le_timeComponent_of_causallyFollows hu
  have hv' := norm_spatialPart_le_timeComponent_of_causallyFollows hv
  rw [minkowskiProduct_self_eq_sq_sub u, minkowskiProduct_self_eq_sq_sub v,
    minkowskiProduct_eq_timeComponent_spatialPart u v]
  have hcs := real_inner_le_norm (spatialPart u) (spatialPart v)
  set a := timeComponent u
  set c := ‖spatialPart u‖
  set b := timeComponent v
  set e := ‖spatialPart v‖
  have hc0 : 0 ≤ c := norm_nonneg _
  have he0 : 0 ≤ e := norm_nonneg _
  have h1 : 0 ≤ a ^ 2 - c ^ 2 := by nlinarith
  have h2 : 0 ≤ a * b - c * e := by nlinarith
  have helem : Real.sqrt (a ^ 2 - c ^ 2) * Real.sqrt (b ^ 2 - e ^ 2) ≤ a * b - c * e :=
    calc Real.sqrt (a ^ 2 - c ^ 2) * Real.sqrt (b ^ 2 - e ^ 2)
        = Real.sqrt ((a ^ 2 - c ^ 2) * (b ^ 2 - e ^ 2)) := (Real.sqrt_mul h1 _).symm
      _ ≤ Real.sqrt ((a * b - c * e) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * e - b * c)])
      _ = a * b - c * e := Real.sqrt_sq h2
  linarith

/-- Reverse triangle inequality on the future causal cone:
`√⟪u, u⟫ₘ + √⟪v, v⟫ₘ ≤ √⟪u + v, u + v⟫ₘ`.
Upstream: `Lorentz.Vector.sqrt_add_sqrt_le_sqrt_add_of_causallyFollows`. -/
theorem sqrt_add_sqrt_le_sqrt_add_of_causallyFollows {d : ℕ}
    {u v : Fin 1 ⊕ Fin d → ℝ} (hu : causallyFollows 0 u) (hv : causallyFollows 0 v) :
    Real.sqrt (minkowskiProduct u u) + Real.sqrt (minkowskiProduct v v) ≤
      Real.sqrt (minkowskiProduct (u + v) (u + v)) := by
  have hcs := sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows hu hv
  have hu1 := (causallyFollows_zero_iff.mp hu).1
  have hv1 := (causallyFollows_zero_iff.mp hv).1
  apply Real.le_sqrt_of_sq_le
  rw [minkowskiProduct_add_self, add_sq, Real.sq_sqrt hu1, Real.sq_sqrt hv1]
  linarith

lemma eq_zero_of_timeComponent_of_spatialPart {d : ℕ} {u : Fin 1 ⊕ Fin d → ℝ}
    (ht : timeComponent u = 0) (hs : spatialPart u = 0) : u = 0 := by
  funext i
  rcases i with i | i
  · fin_cases i; exact ht
  · have h := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) hs
    simpa [spatialPart] using h

/-- Equality in reverse Cauchy–Schwarz holds iff one causal vector is a nonnegative scalar
multiple of the other. Upstream: `minkowskiProduct_eq_iff_of_causallyFollows`. -/
theorem minkowskiProduct_eq_iff_of_causallyFollows {d : ℕ}
    {u v : Fin 1 ⊕ Fin d → ℝ} (hu : causallyFollows 0 u) (hv : causallyFollows 0 v) :
    minkowskiProduct u v =
      Real.sqrt (minkowskiProduct u u) * Real.sqrt (minkowskiProduct v v) ↔
      ∃ μ : ℝ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v) := by
  have hu1 := (causallyFollows_zero_iff.mp hu).1
  have hu2 := (causallyFollows_zero_iff.mp hu).2
  have hv1 := (causallyFollows_zero_iff.mp hv).1
  have hv2 := (causallyFollows_zero_iff.mp hv).2
  constructor
  · intro heq
    have hu' := norm_spatialPart_le_timeComponent_of_causallyFollows hu
    have hv' := norm_spatialPart_le_timeComponent_of_causallyFollows hv
    have hcs := real_inner_le_norm (spatialPart u) (spatialPart v)
    rw [minkowskiProduct_self_eq_sq_sub u, minkowskiProduct_self_eq_sq_sub v,
      minkowskiProduct_eq_timeComponent_spatialPart u v] at heq
    set a := timeComponent u
    set c := ‖spatialPart u‖
    set b := timeComponent v
    set e := ‖spatialPart v‖
    have hc0 : 0 ≤ c := norm_nonneg _
    have he0 : 0 ≤ e := norm_nonneg _
    have h1 : 0 ≤ a ^ 2 - c ^ 2 := by nlinarith
    have h2 : 0 ≤ a * b - c * e := by nlinarith
    have helem : Real.sqrt (a ^ 2 - c ^ 2) * Real.sqrt (b ^ 2 - e ^ 2) ≤ a * b - c * e :=
      calc Real.sqrt (a ^ 2 - c ^ 2) * Real.sqrt (b ^ 2 - e ^ 2)
          = Real.sqrt ((a ^ 2 - c ^ 2) * (b ^ 2 - e ^ 2)) := (Real.sqrt_mul h1 _).symm
        _ ≤ Real.sqrt ((a * b - c * e) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * e - b * c)])
        _ = a * b - c * e := Real.sqrt_sq h2
    have hinner : ⟪spatialPart u, spatialPart v⟫ = c * e := by linarith
    have hsq : Real.sqrt (a ^ 2 - c ^ 2) * Real.sqrt (b ^ 2 - e ^ 2) = a * b - c * e := by
      linarith
    have hprod : (a ^ 2 - c ^ 2) * (b ^ 2 - e ^ 2) = (a * b - c * e) ^ 2 := by
      have := congrArg (· ^ 2) hsq
      rwa [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt (by nlinarith)] at this
    have hadbc : a * e - b * c = 0 := by
      have : (a * e - b * c) ^ 2 = 0 := by linear_combination (-1 : ℝ) * hprod
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have hpar := inner_eq_norm_mul_iff_real.mp hinner
    have hcomp (i : Fin d) : e * u (Sum.inr i) = c * v (Sum.inr i) :=
      congrArg (fun x : EuclideanSpace ℝ (Fin d) => x.ofLp i) hpar
    by_cases ha0 : a = 0
    · have hcz : c = 0 := le_antisymm (ha0 ▸ hu') hc0
      have hu0 : u = 0 := eq_zero_of_timeComponent_of_spatialPart ha0 (norm_eq_zero.mp hcz)
      exact ⟨0, le_rfl, Or.inr (by rw [hu0, zero_smul])⟩
    · have hapos : 0 < a := lt_of_le_of_ne hu2 (Ne.symm ha0)
      refine ⟨b / a, div_nonneg hv2 hapos.le, Or.inl ?_⟩
      funext i
      rw [Pi.smul_apply, smul_eq_mul]
      rcases i with i | i
      · fin_cases i
        change b = b / a * a
        field_simp [ha0]
      · have key : a * v (Sum.inr i) = b * u (Sum.inr i) := by
          by_cases hcz : c = 0
          · have hez : e = 0 := by
              have hae : a * e = 0 := by
                rw [hcz] at hadbc
                linarith
              exact (mul_eq_zero.mp hae).resolve_left ha0
            have hsu : u (Sum.inr i) = 0 :=
              congrArg (fun x : EuclideanSpace ℝ (Fin d) => x.ofLp i) (norm_eq_zero.mp hcz)
            have hsv : v (Sum.inr i) = 0 :=
              congrArg (fun x : EuclideanSpace ℝ (Fin d) => x.ofLp i) (norm_eq_zero.mp hez)
            simp [hsu, hsv]
          · apply mul_right_cancel₀ hcz
            calc a * v (Sum.inr i) * c = a * (c * v (Sum.inr i)) := by ring
              _ = a * (e * u (Sum.inr i)) := by rw [← hcomp i]
              _ = b * c * u (Sum.inr i) := by linear_combination u (Sum.inr i) * hadbc
              _ = b * u (Sum.inr i) * c := by ring
        field_simp [ha0]
        linarith [key]
  · rintro ⟨μ, hμ, rfl | rfl⟩
    · have hlin : minkowskiProduct u (μ • u) = μ * minkowskiProduct u u :=
        minkowskiProduct_smul_right μ u u
      have hquad : minkowskiProduct (μ • u) (μ • u) = μ ^ 2 * minkowskiProduct u u := by
        rw [minkowskiProduct_smul_left, minkowskiProduct_smul_right]; ring
      rw [hlin, hquad, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ,
        mul_left_comm, ← Real.sqrt_mul hu1, Real.sqrt_mul_self hu1]
    · have hlin : minkowskiProduct (μ • v) v = μ * minkowskiProduct v v :=
        minkowskiProduct_smul_left μ v v
      have hquad : minkowskiProduct (μ • v) (μ • v) = μ ^ 2 * minkowskiProduct v v := by
        rw [minkowskiProduct_smul_left, minkowskiProduct_smul_right]; ring
      rw [hlin, hquad, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ,
        mul_assoc, ← Real.sqrt_mul hv1, Real.sqrt_mul_self hv1]

/-- Equality in the reverse triangle inequality holds iff equality holds in reverse
Cauchy–Schwarz. Upstream: `sqrt_add_eq_iff_of_causallyFollows`. -/
theorem sqrt_add_eq_iff_of_causallyFollows {d : ℕ}
    {u v : Fin 1 ⊕ Fin d → ℝ} (hu : causallyFollows 0 u) (hv : causallyFollows 0 v) :
    Real.sqrt (minkowskiProduct (u + v) (u + v)) =
      Real.sqrt (minkowskiProduct u u) + Real.sqrt (minkowskiProduct v v) ↔
      minkowskiProduct u v =
        Real.sqrt (minkowskiProduct u u) * Real.sqrt (minkowskiProduct v v) := by
  have hu1 := (causallyFollows_zero_iff.mp hu).1
  have hv1 := (causallyFollows_zero_iff.mp hv).1
  have hcs := sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows hu hv
  have hsum_nonneg : 0 ≤ minkowskiProduct (u + v) (u + v) := by
    rw [minkowskiProduct_add_self]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (minkowskiProduct u u))
      (Real.sqrt_nonneg (minkowskiProduct v v))]
  constructor
  · intro heq
    have hsq := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt hsum_nonneg, minkowskiProduct_add_self, add_sq,
      Real.sq_sqrt hu1, Real.sq_sqrt hv1] at hsq
    linarith
  · intro heq
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hsum_nonneg, minkowskiProduct_add_self, add_sq,
      Real.sq_sqrt hu1, Real.sq_sqrt hv1, heq]
    ring

/-- Proper time `√⟪p - q, p - q⟫ₘ` along a straight segment from `q` to `p`.
Upstream: `SpaceTime.properTime`. -/
noncomputable def properTime {d : ℕ} (q p : Fin 1 ⊕ Fin d → ℝ) : ℝ :=
  Real.sqrt (minkowskiProduct (p - q) (p - q))

/-- Upstream: `SpaceTime.properTime_pos_ofTimeLike`. -/
lemma properTime_pos_ofTimeLike {d : ℕ} (q p : Fin 1 ⊕ Fin d → ℝ)
    (h : causalCharacter (p - q) = .timeLike) :
    0 < properTime q p :=
  Real.sqrt_pos_of_pos ((timeLike_iff_norm_sq_pos (p - q)).mp h)

/-- Upstream: `SpaceTime.properTime_zero_ofLightLike`. -/
lemma properTime_zero_ofLightLike {d : ℕ} (q p : Fin 1 ⊕ Fin d → ℝ)
    (h : causalCharacter (p - q) = .lightLike) :
    properTime q p = 0 := by
  rw [properTime, (lightLike_iff_norm_sq_zero (p - q)).mp h, Real.sqrt_zero]

/-- Upstream: `SpaceTime.properTime_zero_ofSpaceLike`. -/
lemma properTime_zero_ofSpaceLike {d : ℕ} (q p : Fin 1 ⊕ Fin d → ℝ)
    (h : causalCharacter (p - q) = .spaceLike) :
    properTime q p = 0 :=
  Real.sqrt_eq_zero_of_nonpos ((spaceLike_iff_norm_sq_neg (p - q)).mp h).le

/-- Proper time is invariant under `LorentzGroup d`. -/
theorem properTime_lorentzGroup_invariant {d : ℕ}
    {Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ} (hΛ : Λ ∈ LorentzGroup d)
    (q p : Fin 1 ⊕ Fin d → ℝ) :
    properTime (Λ *ᵥ q) (Λ *ᵥ p) = properTime q p := by
  unfold properTime
  rw [← mulVec_sub, minkowskiProduct_mulVec_lorentzGroup hΛ]

/-- Twin paradox with instantaneous turnaround in `1 + 3` Minkowski space.
Upstream: `SpecialRelativity.InstantaneousTwinParadox`. -/
structure InstantaneousTwinParadox where
  startPoint : Fin 1 ⊕ Fin 3 → ℝ
  endPoint : Fin 1 ⊕ Fin 3 → ℝ
  twinBMid : Fin 1 ⊕ Fin 3 → ℝ
  endPoint_causallyFollows_startPoint : causallyFollows startPoint endPoint
  twinBMid_causallyFollows_startPoint : causallyFollows startPoint twinBMid
  endPoint_causallyFollows_twinBMid : causallyFollows twinBMid endPoint

namespace InstantaneousTwinParadox

variable (T : InstantaneousTwinParadox)

/-- Upstream: `InstantaneousTwinParadox.properTimeTwinA`. -/
noncomputable def properTimeTwinA : ℝ := properTime T.startPoint T.endPoint

/-- Upstream: `InstantaneousTwinParadox.properTimeTwinB`. -/
noncomputable def properTimeTwinB : ℝ :=
  properTime T.startPoint T.twinBMid + properTime T.twinBMid T.endPoint

/-- Proper-time age excess `τ_A - τ_B`. Upstream: `InstantaneousTwinParadox.ageGap`. -/
noncomputable def ageGap : ℝ := T.properTimeTwinA - T.properTimeTwinB

/-- Upstream: `InstantaneousTwinParadox.ageGap_eq`. -/
lemma ageGap_eq :
    T.ageGap = Real.sqrt (minkowskiProduct
        ((T.twinBMid - T.startPoint) + (T.endPoint - T.twinBMid))
        ((T.twinBMid - T.startPoint) + (T.endPoint - T.twinBMid))) -
      (Real.sqrt (minkowskiProduct (T.twinBMid - T.startPoint) (T.twinBMid - T.startPoint)) +
        Real.sqrt (minkowskiProduct (T.endPoint - T.twinBMid) (T.endPoint - T.twinBMid))) := by
  have hsum : T.endPoint - T.startPoint =
      (T.twinBMid - T.startPoint) + (T.endPoint - T.twinBMid) := by abel
  unfold ageGap properTimeTwinA properTimeTwinB properTime
  rw [hsum]

/-- Twin A ages at least as much as Twin B (`0 ≤ ageGap`).
Upstream: `InstantaneousTwinParadox.ageGap_nonneg`. -/
theorem ageGap_nonneg : 0 ≤ T.ageGap := by
  have hu := causallyFollows_zero_sub T.twinBMid_causallyFollows_startPoint
  have hv := causallyFollows_zero_sub T.endPoint_causallyFollows_twinBMid
  have h := sqrt_add_sqrt_le_sqrt_add_of_causallyFollows hu hv
  rw [ageGap_eq]
  linarith

/-- The age gap vanishes iff Twin B's midpoint lies on the straight segment between `startPoint`
and `endPoint`. Upstream: `InstantaneousTwinParadox.ageGap_eq_zero_iff`. -/
theorem ageGap_eq_zero_iff :
    T.ageGap = 0 ↔
      ∃ μ ∈ Set.Icc (0 : ℝ) 1, T.twinBMid = T.startPoint + μ • (T.endPoint - T.startPoint) := by
  have hu := causallyFollows_zero_sub T.twinBMid_causallyFollows_startPoint
  have hv := causallyFollows_zero_sub T.endPoint_causallyFollows_twinBMid
  have hsum : T.endPoint - T.startPoint =
      (T.twinBMid - T.startPoint) + (T.endPoint - T.twinBMid) := by abel
  rw [ageGap_eq, sub_eq_zero, sqrt_add_eq_iff_of_causallyFollows hu hv,
    minkowskiProduct_eq_iff_of_causallyFollows hu hv]
  constructor
  · rintro ⟨l, hl, h | h⟩
    · refine ⟨1 / (1 + l), ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have hw : T.endPoint - T.startPoint = (1 + l) • (T.twinBMid - T.startPoint) := by
        rw [hsum, h, add_smul, one_smul]
      rw [hw, smul_smul, show 1 / (1 + l) * (1 + l) = 1 by field_simp, one_smul]
      abel
    · refine ⟨l / (1 + l), ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have hw : T.endPoint - T.startPoint = (1 + l) • (T.endPoint - T.twinBMid) := by
        rw [hsum, h, add_smul, one_smul]
        abel
      rw [hw, smul_smul, show l / (1 + l) * (1 + l) = l by field_simp, ← h]
      abel
  · rintro ⟨μ, ⟨h0, h1⟩, hmid⟩
    have hu' : T.twinBMid - T.startPoint = μ • (T.endPoint - T.startPoint) := by
      rw [hmid]; abel
    have hv' : T.endPoint - T.twinBMid = (1 - μ) • (T.endPoint - T.startPoint) := by
      rw [hmid, sub_smul, one_smul]; abel
    by_cases hμ : μ = 0
    · refine ⟨0, le_rfl, Or.inr ?_⟩
      rw [hu', hμ, zero_smul, zero_smul]
    · refine ⟨(1 - μ) / μ, div_nonneg (by linarith) (lt_of_le_of_ne h0 (Ne.symm hμ)).le, Or.inl ?_⟩
      rw [hu', hv', smul_smul, show (1 - μ) / μ * μ = 1 - μ by field_simp]

end InstantaneousTwinParadox

end Causality

/-! ## B. Schwarzschild incompressible fluid sphere and exterior junction
(upstream `PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean`) -/

/-- Schwarzschild's 1916 interior incompressible fluid sphere joined to the exterior Schwarzschild
metric. Upstream: `GeneralRelativity.IncompressibleSphere`. -/
structure IncompressibleSphere where
  Rc : ℝ
  Ra : ℝ
  ρ₀ : ℝ
  Rc_pos : 0 < Rc
  Ra_pos : 0 < Ra
  Ra_lt_Rc : Ra < Rc
  ρ₀_pos : 0 < ρ₀

namespace IncompressibleSphere

variable (S : IncompressibleSphere)

/-- Schwarzschild radius `r_s = Ra³ / Rc²`. Upstream: `IncompressibleSphere.rs`. -/
noncomputable def rs : ℝ := S.Ra ^ 3 / S.Rc ^ 2

/-- Surface polar angle `arcsin (Ra / Rc)`. Upstream: `IncompressibleSphere.chia`. -/
noncomputable def chia : ℝ := Real.arcsin (S.Ra / S.Rc)

/-- Cosine of the surface angle `√(1 - Ra² / Rc²)`. Upstream: `IncompressibleSphere.cosChia`. -/
noncomputable def cosChia : ℝ := Real.sqrt (1 - S.Ra ^ 2 / S.Rc ^ 2)

lemma one_sub_sq_div_sq_pos : 0 < 1 - S.Ra ^ 2 / S.Rc ^ 2 := by
  have h2 : 0 < S.Rc ^ 2 := pow_pos S.Rc_pos 2
  have h3 : S.Ra ^ 2 < S.Rc ^ 2 := by nlinarith [S.Ra_pos, S.Ra_lt_Rc, S.Rc_pos]
  rwa [sub_pos, div_lt_one h2]

lemma cosChia_sq : S.cosChia ^ 2 = 1 - S.Ra ^ 2 / S.Rc ^ 2 :=
  Real.sq_sqrt S.one_sub_sq_div_sq_pos.le

lemma cosChia_eq_cos_chia : S.cosChia = Real.cos S.chia := by
  unfold cosChia chia
  rw [Real.cos_arcsin, div_pow]

lemma cosChia_pos : 0 < S.cosChia := Real.sqrt_pos.mpr S.one_sub_sq_div_sq_pos

lemma cosChia_lt_one : S.cosChia < 1 := by
  unfold cosChia
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
  have : 0 < S.Ra ^ 2 / S.Rc ^ 2 := div_pos (pow_pos S.Ra_pos 2) (pow_pos S.Rc_pos 2)
  linarith

/-- Upstream: `IncompressibleSphere.rs_div_Ra`. -/
lemma rs_div_Ra : S.rs / S.Ra = Real.sin S.chia ^ 2 := by
  unfold rs chia
  have h1 : -1 ≤ S.Ra / S.Rc := by linarith [div_pos S.Ra_pos S.Rc_pos]
  have h2 : S.Ra / S.Rc ≤ 1 := (div_le_one S.Rc_pos).mpr S.Ra_lt_Rc.le
  rw [Real.sin_arcsin h1 h2, div_pow]
  field_simp [S.Ra_pos.ne', S.Rc_pos.ne']

/-- The fluid surface sits strictly outside its Schwarzschild radius.
Upstream: `IncompressibleSphere.rs_lt_Ra`. -/
lemma rs_lt_Ra : S.rs < S.Ra := by
  unfold rs
  rw [div_lt_iff₀ (pow_pos S.Rc_pos 2)]
  have h3 : S.Ra ^ 2 < S.Rc ^ 2 := by nlinarith [S.Ra_pos, S.Ra_lt_Rc, S.Rc_pos]
  nlinarith [mul_lt_mul_of_pos_left h3 S.Ra_pos]

/-- Interior isotropic fluid pressure. Upstream: `IncompressibleSphere.pressure`. -/
noncomputable def pressure (χ : ℝ) : ℝ :=
  S.ρ₀ * (2 * S.cosChia / (3 * S.cosChia - Real.cos χ)) - S.ρ₀

/-- Pressure vanishes at the surface. Upstream: `IncompressibleSphere.pressure_chia`. -/
lemma pressure_chia : S.pressure S.chia = 0 := by
  unfold pressure
  rw [← S.cosChia_eq_cos_chia]
  have hc : S.cosChia ≠ 0 := S.cosChia_pos.ne'
  rw [show 3 * S.cosChia - S.cosChia = 2 * S.cosChia by ring,
    div_self (mul_ne_zero two_ne_zero hc)]
  ring

/-- Central pressure is positive iff `1 / 3 < cosChia`.
Upstream: `IncompressibleSphere.pressure_zero_pos_iff`. -/
theorem pressure_zero_pos_iff : 0 < S.pressure 0 ↔ 1 / 3 < S.cosChia := by
  constructor
  · intro hp
    by_contra hle
    have hle' : S.cosChia ≤ 1 / 3 := not_lt.mp hle
    unfold pressure at hp
    rw [Real.cos_zero] at hp
    rcases lt_or_eq_of_le hle' with h | h
    · have hd : 3 * S.cosChia - 1 < 0 := by linarith
      have hq : 2 * S.cosChia / (3 * S.cosChia - 1) < 0 :=
        div_neg_of_pos_of_neg (by linarith [S.cosChia_pos]) hd
      linarith [S.ρ₀_pos, mul_neg_of_pos_of_neg S.ρ₀_pos hq]
    · have hd : 3 * S.cosChia - 1 = 0 := by linarith
      rw [hd, div_zero, mul_zero] at hp
      linarith [S.ρ₀_pos]
  · intro hsub
    unfold pressure
    rw [Real.cos_zero]
    have hd : 0 < 3 * S.cosChia - 1 := by linarith
    have hlt := S.cosChia_lt_one
    have hrew : S.ρ₀ * (2 * S.cosChia / (3 * S.cosChia - 1)) - S.ρ₀ =
        S.ρ₀ * (1 - S.cosChia) / (3 * S.cosChia - 1) := by
      apply mul_right_cancel₀ hd.ne'
      calc (S.ρ₀ * (2 * S.cosChia / (3 * S.cosChia - 1)) - S.ρ₀) * (3 * S.cosChia - 1)
          = S.ρ₀ * (2 * S.cosChia) - S.ρ₀ * (3 * S.cosChia - 1) := by
              rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
        _ = S.ρ₀ * (1 - S.cosChia) := by ring
        _ = S.ρ₀ * (1 - S.cosChia) / (3 * S.cosChia - 1) * (3 * S.cosChia - 1) :=
              (div_mul_cancel₀ _ hd.ne').symm
    rw [hrew]
    exact div_pos (mul_pos S.ρ₀_pos (by linarith)) hd

/-- Schwarzschild–Buchdahl compactness bound: `1 / 3 < cosChia ↔ 9 / 8 * rs < Ra`.
Upstream: `IncompressibleSphere.one_third_lt_cosChia_iff_rs`. -/
theorem one_third_lt_cosChia_iff_rs : 1 / 3 < S.cosChia ↔ 9 / 8 * S.rs < S.Ra := by
  have hsq : 1 / 3 < S.cosChia ↔ S.Ra ^ 2 < 8 / 9 * S.Rc ^ 2 := by
    unfold cosChia
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have h2 : 0 < S.Rc ^ 2 := pow_pos S.Rc_pos 2
    have key : 1 - S.Ra ^ 2 / S.Rc ^ 2 = (S.Rc ^ 2 - S.Ra ^ 2) / S.Rc ^ 2 := by
      field_simp [S.Rc_pos.ne']
    rw [key, lt_div_iff₀ h2]
    constructor <;> intro h <;> linarith
  rw [hsq]
  unfold rs
  have h2 : 0 < S.Rc ^ 2 := pow_pos S.Rc_pos 2
  rw [mul_div_assoc', div_lt_iff₀ h2]
  constructor
  · intro h; nlinarith [S.Ra_pos]
  · intro h
    have h1 : S.Ra * (9 / 8 * S.Ra ^ 2) < S.Ra * S.Rc ^ 2 := by linarith
    have := lt_of_mul_lt_mul_left h1 S.Ra_pos.le
    linarith

/-- Interior metric coefficient `g_tt`. Upstream: `IncompressibleSphere.gttIn`. -/
noncomputable def gttIn (r : ℝ) : ℝ :=
  (3 / 2 * S.cosChia - 1 / 2 * Real.sqrt (1 - r ^ 2 / S.Rc ^ 2)) ^ 2

/-- Interior metric coefficient `g_rr`. Upstream: `IncompressibleSphere.grrIn`. -/
noncomputable def grrIn (r : ℝ) : ℝ := 1 / (1 - r ^ 2 / S.Rc ^ 2)

/-- Exterior Schwarzschild metric coefficient `g_tt = 1 - r_s / r`.
Upstream: `IncompressibleSphere.gttOut`. -/
noncomputable def gttOut (r : ℝ) : ℝ := 1 - S.rs / r

/-- Exterior Schwarzschild metric coefficient `g_rr = 1 / (1 - r_s / r)`.
Upstream: `IncompressibleSphere.grrOut`. -/
noncomputable def grrOut (r : ℝ) : ℝ := 1 / (1 - S.rs / r)

/-- Interior and exterior `g_tt` agree at `r = Ra`. Upstream: `IncompressibleSphere.gttIn_Ra`. -/
theorem gttIn_Ra : S.gttIn S.Ra = S.gttOut S.Ra := by
  have hca : Real.sqrt (1 - S.Ra ^ 2 / S.Rc ^ 2) = S.cosChia := rfl
  unfold gttIn gttOut rs
  rw [hca, show (3 / 2 * S.cosChia - 1 / 2 * S.cosChia) ^ 2 = S.cosChia ^ 2 by ring,
    S.cosChia_sq]
  field_simp [S.Ra_pos.ne', S.Rc_pos.ne']

/-- Interior and exterior `g_rr` agree at `r = Ra`. Upstream: `IncompressibleSphere.grrIn_Ra`. -/
theorem grrIn_Ra : S.grrIn S.Ra = S.grrOut S.Ra := by
  unfold grrIn grrOut rs
  congr 1
  field_simp [S.Ra_pos.ne', S.Rc_pos.ne']

end IncompressibleSphere

/-! ## C. FLRW Friedmann equations, fluid continuity, barotropic scaling and de Sitter
(upstream `Physlib/Cosmology/FLRW/{Basic,MatterContent,DeSitter}.lean`) -/

/-- Speed of light in a chosen system of units. Upstream: `SpeedOfLight`. -/
structure SpeedOfLight where
  val : ℝ
  pos : 0 < val

namespace SpeedOfLight

instance : Coe SpeedOfLight ℝ := ⟨SpeedOfLight.val⟩

@[simp] lemma val_pos (c : SpeedOfLight) : 0 < (c : ℝ) := c.pos
@[simp] lemma val_ne_zero (c : SpeedOfLight) : (c : ℝ) ≠ 0 := c.pos.ne'

end SpeedOfLight

namespace CosmologyFLRW

/-- Spatial slice geometry of an FLRW universe. Upstream: `Cosmology.SpatialGeometry`. -/
inductive SpatialGeometry : Type where
  | Spherical (k : ℝ) (h : k < 0)
  | Flat
  | Saddle (k : ℝ) (h : k > 0)

/-- Curvature parameter `k` entering the first Friedmann equation.
Upstream: `Cosmology.SpatialGeometry.curvature`. -/
noncomputable def SpatialGeometry.curvature : SpatialGeometry → ℝ
  | .Spherical k _ => 1 / k ^ 2
  | .Flat => 0
  | .Saddle k _ => -1 / k ^ 2

@[simp] lemma SpatialGeometry.curvature_flat : SpatialGeometry.Flat.curvature = 0 := rfl

/-- FLRW cosmological model on an open order-connected cosmic-time interval `I ⊆ ℝ`.
Upstream: `Cosmology.FLRW`. -/
structure FLRW where
  I : Set ℝ
  isOpen_I : IsOpen I
  ordConnected_I : I.OrdConnected
  a : ℝ → ℝ
  a_pos : ∀ t ∈ I, 0 < a t
  differentiableOn_a : DifferentiableOn ℝ a I
  differentiableOn_deriv_a : DifferentiableOn ℝ (deriv a) I
  geometry : SpatialGeometry

/-- Homogeneous cosmic fluid `(ρ, p)`. Upstream: `Cosmology.CosmicFluid`. -/
structure CosmicFluid where
  ρ : ℝ → ℝ
  p : ℝ → ℝ

/-- Empty vacuum fluid `(0, 0)`. Upstream: `Cosmology.CosmicFluid.empty`. -/
def CosmicFluid.empty : CosmicFluid := ⟨fun _ => 0, fun _ => 0⟩

/-- Effective mass density `ρ_Λ = Λ c² / (8 π G)` of `Λ`.
Upstream: `Cosmology.FLRW.FriedmannEquation.cosmologicalConstantDensity`. -/
noncomputable def cosmologicalConstantDensity (Λ G : ℝ) (c : SpeedOfLight) : ℝ :=
  Λ * (c : ℝ) ^ 2 / (8 * Real.pi * G)

/-- Effective pressure `p_Λ = -ρ_Λ c²` of `Λ`.
Upstream: `Cosmology.FLRW.FriedmannEquation.cosmologicalConstantPressure`. -/
noncomputable def cosmologicalConstantPressure (Λ G : ℝ) (c : SpeedOfLight) : ℝ :=
  -(cosmologicalConstantDensity Λ G c) * (c : ℝ) ^ 2

/-- Equation of state `p(t) = w(t) ρ(t) c²`.
Upstream: `Cosmology.CosmicFluid.EquationOfState`. -/
def CosmicFluid.EquationOfState (F : CosmicFluid) (w : ℝ → ℝ) (c : SpeedOfLight) : Prop :=
  ∀ t, F.p t = w t * F.ρ t * (c : ℝ) ^ 2

/-- First-order Friedmann equation `(a'/a)² = (8πG/3) ρ - k c² / a² + Λ c² / 3`.
Upstream: `Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann`. -/
def FirstOrderFriedmann (a ρ : ℝ → ℝ) (k Λ G : ℝ) (c : SpeedOfLight) (t : ℝ) : Prop :=
  (deriv a t / a t) ^ 2 =
    (8 * Real.pi * G / 3) * ρ t - k * (c : ℝ) ^ 2 / (a t) ^ 2 + Λ * (c : ℝ) ^ 2 / 3

/-- Second-order Friedmann (acceleration) equation
`a''/a = -(4πG/3) (ρ + 3 p / c²) + Λ c² / 3`.
Upstream: `Cosmology.FLRW.FriedmannEquation.SecondOrderFriedmann`. -/
def SecondOrderFriedmann (a ρ p : ℝ → ℝ) (Λ G : ℝ) (c : SpeedOfLight) (t : ℝ) : Prop :=
  deriv (deriv a) t / a t =
    -(4 * Real.pi * G / 3) * (ρ t + 3 * p t / (c : ℝ) ^ 2) + Λ * (c : ℝ) ^ 2 / 3

/-- Hubble parameter `H(t) = a'(t) / a(t)`.
Upstream: `Cosmology.FLRW.FriedmannEquation.hubbleConstant`. -/
noncomputable def hubbleConstant (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv a t / a t

/-- Deceleration parameter `q(t) = -(a''(t) a(t)) / (a'(t))²`.
Upstream: `Cosmology.FLRW.FriedmannEquation.decelerationParameter`. -/
noncomputable def decelerationParameter (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(deriv (deriv a) t * a t) / (deriv a t) ^ 2

/-- Quotient-rule derivative `H' = (a'' a - (a')²) / a²`.
Upstream: `Cosmology.FLRW.FriedmannEquation.deriv_hubbleConstant`. -/
lemma deriv_hubbleConstant {a : ℝ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hda : DifferentiableAt ℝ (deriv a) t) (haz : a t ≠ 0) :
    deriv (hubbleConstant a) t =
      (deriv (deriv a) t * a t - (deriv a t) ^ 2) / (a t) ^ 2 := by
  change deriv (deriv a / a) t = _
  simpa only [sq] using (hda.hasDerivAt.div ha.hasDerivAt haz).deriv

/-- Solution predicate pairing an `FLRW` model and a `CosmicFluid` under both Friedmann equations.
Upstream: `Cosmology.FLRW.FriedmannSolution`. -/
structure FLRW.FriedmannSolution (U : FLRW) (F : CosmicFluid) (Λ G : ℝ) (c : SpeedOfLight) :
    Prop where
  firstOrder : ∀ t ∈ U.I, FirstOrderFriedmann U.a F.ρ U.geometry.curvature Λ G c t
  secondOrder : ∀ t ∈ U.I, SecondOrderFriedmann U.a F.ρ F.p Λ G c t

/-- Relativistic fluid continuity equation `ρ' + 3 H (ρ + p / c²) = 0`.
Upstream: `Cosmology.FLRW.FriedmannEquation.ContinuityEquation`. -/
def ContinuityEquation (a ρ p : ℝ → ℝ) (c : SpeedOfLight) (t : ℝ) : Prop :=
  deriv ρ t + 3 * hubbleConstant a t * (ρ t + p t / (c : ℝ) ^ 2) = 0

/-- Time derivative of the first-order Friedmann equation.
Upstream: `Cosmology.FLRW.FriedmannEquation.deriv_firstOrderFriedmann`. -/
lemma deriv_firstOrderFriedmann {a ρ : ℝ → ℝ} {k Λ G : ℝ} {c : SpeedOfLight} {t : ℝ}
    (ha : a t ≠ 0) (hd1 : DifferentiableAt ℝ a t) (hd2 : DifferentiableAt ℝ (deriv a) t)
    (hdρ : DifferentiableAt ℝ ρ t) (hF1 : ∀ᶠ s in 𝓝 t, FirstOrderFriedmann a ρ k Λ G c s) :
    2 * (deriv a t / a t) * (deriv (deriv a) t / a t - (deriv a t / a t) ^ 2) =
      8 * Real.pi * G / 3 * deriv ρ t +
        2 * k * (c : ℝ) ^ 2 * (deriv a t / a t) / (a t) ^ 2 := by
  have hL : HasDerivAt (fun s => (deriv a s / a s) ^ 2)
      (2 * (deriv a t / a t) * (deriv (deriv a) t / a t - (deriv a t / a t) ^ 2)) t := by
    refine ((hd2.hasDerivAt.div hd1.hasDerivAt ha).pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, Pi.div_apply]
    field_simp [ha]
  have hR : HasDerivAt (fun s => 8 * Real.pi * G / 3 * ρ s - k * (c : ℝ) ^ 2 / a s ^ 2 +
      Λ * (c : ℝ) ^ 2 / 3)
      (8 * Real.pi * G / 3 * deriv ρ t +
        2 * k * (c : ℝ) ^ 2 * (deriv a t / a t) / (a t) ^ 2) t := by
    refine (((hdρ.hasDerivAt.const_mul (8 * Real.pi * G / 3)).sub
      ((hasDerivAt_const t (k * (c : ℝ) ^ 2)).div (hd1.hasDerivAt.pow 2)
        (pow_ne_zero 2 ha))).add_const (Λ * (c : ℝ) ^ 2 / 3)).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, zero_mul, zero_sub, Pi.pow_apply]
    field_simp [ha]
    ring
  exact hL.unique (hR.congr_of_eventuallyEq hF1)

/-- Fluid continuity follows from the first-order (locally near `t`) and second-order Friedmann
equations. Upstream: `Cosmology.FLRW.FriedmannEquation.continuityEquation_of_friedmann`. -/
theorem continuityEquation_of_friedmann {a ρ p : ℝ → ℝ} {k Λ G : ℝ} {c : SpeedOfLight} {t : ℝ}
    (hG : G ≠ 0) (ha : a t ≠ 0) (hd1 : DifferentiableAt ℝ a t)
    (hd2 : DifferentiableAt ℝ (deriv a) t) (hdρ : DifferentiableAt ℝ ρ t)
    (hF1 : ∀ᶠ s in 𝓝 t, FirstOrderFriedmann a ρ k Λ G c s)
    (hF2 : SecondOrderFriedmann a ρ p Λ G c t) :
    ContinuityEquation a ρ p c t := by
  have hd := deriv_firstOrderFriedmann ha hd1 hd2 hdρ hF1
  have h1 := hF1.self_of_nhds
  unfold FirstOrderFriedmann at h1
  unfold SecondOrderFriedmann at hF2
  unfold ContinuityEquation hubbleConstant
  have hG3 : 8 * Real.pi * G / 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG) (by norm_num)
  apply mul_left_cancel₀ hG3
  linear_combination -hd + 2 * (deriv a t / a t) * hF2 - 2 * (deriv a t / a t) * h1

/-- Conversely, the second-order Friedmann equation follows from the first-order equation and
continuity whenever `a'(t) ≠ 0`.
Upstream: `Cosmology.FLRW.FriedmannEquation.secondOrderFriedmann_of_continuityEquation`. -/
theorem secondOrderFriedmann_of_continuityEquation {a ρ p : ℝ → ℝ} {k Λ G : ℝ}
    {c : SpeedOfLight} {t : ℝ} (ha : a t ≠ 0) (ha' : deriv a t ≠ 0)
    (hd1 : DifferentiableAt ℝ a t) (hd2 : DifferentiableAt ℝ (deriv a) t)
    (hdρ : DifferentiableAt ℝ ρ t)
    (hF1 : ∀ᶠ s in 𝓝 t, FirstOrderFriedmann a ρ k Λ G c s)
    (hC : ContinuityEquation a ρ p c t) :
    SecondOrderFriedmann a ρ p Λ G c t := by
  have hd := deriv_firstOrderFriedmann ha hd1 hd2 hdρ hF1
  have h1 := hF1.self_of_nhds
  unfold FirstOrderFriedmann at h1
  unfold ContinuityEquation hubbleConstant at hC
  unfold SecondOrderFriedmann
  have hH : 2 * (deriv a t / a t) ≠ 0 := mul_ne_zero two_ne_zero (div_ne_zero ha' ha)
  apply mul_left_cancel₀ hH
  linear_combination hd + 8 * Real.pi * G / 3 * hC + 2 * (deriv a t / a t) * h1

/-- Every `FLRW.FriedmannSolution` with differentiable `ρ` satisfies `ContinuityEquation` on `U.I`.
Upstream: `Cosmology.FLRW.FriedmannSolution.continuityEquation`. -/
theorem FLRW.FriedmannSolution.continuityEquation {U : FLRW} {F : CosmicFluid}
    {Λ G : ℝ} {c : SpeedOfLight} (h : U.FriedmannSolution F Λ G c) (hG : G ≠ 0) {t : ℝ}
    (ht : t ∈ U.I) (hdρ : DifferentiableAt ℝ F.ρ t) :
    ContinuityEquation U.a F.ρ F.p c t :=
  continuityEquation_of_friedmann hG (U.a_pos t ht).ne'
    (U.differentiableOn_a.differentiableAt (U.isOpen_I.mem_nhds ht))
    (U.differentiableOn_deriv_a.differentiableAt (U.isOpen_I.mem_nhds ht))
    hdρ (Filter.eventually_of_mem (U.isOpen_I.mem_nhds ht) h.firstOrder) (h.secondOrder t ht)

/-- Barotropic density scaling law `ρ(t) = ρ(t₀) (a(t) / a(t₀))^(-3(1+w))`.
Upstream: `Cosmology.FLRW.FriedmannEquation.density_scaling`. -/
theorem density_scaling {a : ℝ → ℝ} {F : CosmicFluid} {w : ℝ} {c : SpeedOfLight}
    (hd1 : Differentiable ℝ a) (hdρ : Differentiable ℝ F.ρ) (hapos : ∀ s, 0 < a s)
    (hp : F.EquationOfState (fun _ => w) c) (hC : ∀ s, ContinuityEquation a F.ρ F.p c s)
    (t t₀ : ℝ) :
    F.ρ t = F.ρ t₀ * (a t / a t₀) ^ (-(3 * (1 + w))) := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  have hderiv (τ : ℝ) : HasDerivAt (fun σ : ℝ => F.ρ σ * a σ ^ (3 * (1 + w))) 0 τ := by
    have hA := (hd1 τ).hasDerivAt
    have hR := (hdρ τ).hasDerivAt
    have hP := hA.rpow_const (p := 3 * (1 + w)) (Or.inl (hapos τ).ne')
    refine (hR.mul hP).congr_deriv ?_
    have hcont := hC τ
    unfold ContinuityEquation hubbleConstant at hcont
    rw [hp τ] at hcont
    have hsimp : w * F.ρ τ * (c : ℝ) ^ 2 / (c : ℝ) ^ 2 = w * F.ρ τ := by field_simp [hc]
    rw [hsimp] at hcont
    have hρ' : deriv F.ρ τ = -3 * (1 + w) * (deriv a τ / a τ) * F.ρ τ := by
      linear_combination hcont
    rw [hρ', Real.rpow_sub_one (hapos τ).ne']
    field_simp [(hapos τ).ne']
    ring
  have hconst := is_const_of_deriv_eq_zero (fun τ => (hderiv τ).differentiableAt)
    (fun τ => (hderiv τ).deriv) t t₀
  have h1 := Real.rpow_pos_of_pos (hapos t) (3 * (1 + w))
  have h0 := Real.rpow_pos_of_pos (hapos t₀) (3 * (1 + w))
  rw [Real.rpow_neg (div_pos (hapos t) (hapos t₀)).le,
    Real.div_rpow (hapos t).le (hapos t₀).le]
  field_simp [h1.ne', h0.ne']
  linear_combination hconst

/-- Dust (`w = 0`): `ρ(t) = ρ(t₀) (a(t₀) / a(t))³`.
Upstream: `Cosmology.FLRW.FriedmannEquation.density_scaling_dust`. -/
lemma density_scaling_dust {a : ℝ → ℝ} {F : CosmicFluid} {c : SpeedOfLight}
    (hd1 : Differentiable ℝ a) (hdρ : Differentiable ℝ F.ρ) (hapos : ∀ s, 0 < a s)
    (hp : F.EquationOfState (fun _ => 0) c) (hC : ∀ s, ContinuityEquation a F.ρ F.p c s)
    (t t₀ : ℝ) :
    F.ρ t = F.ρ t₀ * (a t₀ / a t) ^ 3 := by
  rw [density_scaling hd1 hdρ hapos hp hC t t₀]
  have hx : 0 < a t / a t₀ := div_pos (hapos t) (hapos t₀)
  rw [show -(3 * (1 + (0 : ℝ))) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_natCast, ← inv_pow, inv_div]

/-- Radiation (`w = 1/3`): `ρ(t) = ρ(t₀) (a(t₀) / a(t))⁴`.
Upstream: `Cosmology.FLRW.FriedmannEquation.density_scaling_radiation`. -/
lemma density_scaling_radiation {a : ℝ → ℝ} {F : CosmicFluid} {c : SpeedOfLight}
    (hd1 : Differentiable ℝ a) (hdρ : Differentiable ℝ F.ρ) (hapos : ∀ s, 0 < a s)
    (hp : F.EquationOfState (fun _ => 1 / 3) c) (hC : ∀ s, ContinuityEquation a F.ρ F.p c s)
    (t t₀ : ℝ) :
    F.ρ t = F.ρ t₀ * (a t₀ / a t) ^ 4 := by
  rw [density_scaling hd1 hdρ hapos hp hC t t₀]
  have hx : 0 < a t / a t₀ := div_pos (hapos t) (hapos t₀)
  rw [show -(3 * (1 + (1 / 3 : ℝ))) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_natCast, ← inv_pow, inv_div]

/-- Vacuum energy (`w = -1`): `ρ` is constant.
Upstream: `Cosmology.FLRW.FriedmannEquation.density_scaling_vacuum`. -/
lemma density_scaling_vacuum {a : ℝ → ℝ} {F : CosmicFluid} {c : SpeedOfLight}
    (hd1 : Differentiable ℝ a) (hdρ : Differentiable ℝ F.ρ) (hapos : ∀ s, 0 < a s)
    (hp : F.EquationOfState (fun _ => -1) c) (hC : ∀ s, ContinuityEquation a F.ρ F.p c s)
    (t t₀ : ℝ) :
    F.ρ t = F.ρ t₀ := by
  rw [density_scaling hd1 hdρ hapos hp hC t t₀,
    show -(3 * (1 + (-1 : ℝ))) = 0 by norm_num, Real.rpow_zero, mul_one]

/-- de Sitter scale factor `a(t) = a₀ exp(σ √(Λ / 3) c t)` (`σ = ±1`).
Upstream: `Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor`. -/
noncomputable def deSitterScaleFactor (a₀ σ Λ : ℝ) (c : SpeedOfLight) : ℝ → ℝ :=
  fun t => a₀ * Real.exp (σ * Real.sqrt (Λ / 3) * (c : ℝ) * t)

lemma deriv_deSitterScaleFactor (a₀ σ Λ : ℝ) (c : SpeedOfLight) :
    deriv (deSitterScaleFactor a₀ σ Λ c) =
      fun t => a₀ * (σ * Real.sqrt (Λ / 3) * (c : ℝ)) *
        Real.exp (σ * Real.sqrt (Λ / 3) * (c : ℝ) * t) := by
  funext t
  have h := (((hasDerivAt_id t).const_mul (σ * Real.sqrt (Λ / 3) * (c : ℝ))).exp).const_mul a₀
  refine (h.congr_deriv ?_).deriv
  simp only [id_eq]
  ring

lemma deriv_deriv_deSitterScaleFactor (a₀ σ Λ : ℝ) (c : SpeedOfLight) :
    deriv (deriv (deSitterScaleFactor a₀ σ Λ c)) =
      fun t => a₀ * (σ * Real.sqrt (Λ / 3) * (c : ℝ)) * (σ * Real.sqrt (Λ / 3) * (c : ℝ)) *
        Real.exp (σ * Real.sqrt (Λ / 3) * (c : ℝ) * t) := by
  rw [deriv_deSitterScaleFactor]
  funext t
  have h := (((hasDerivAt_id t).const_mul (σ * Real.sqrt (Λ / 3) * (c : ℝ))).exp).const_mul
    (a₀ * (σ * Real.sqrt (Λ / 3) * (c : ℝ)))
  refine (h.congr_deriv ?_).deriv
  simp only [id_eq]
  ring

/-- Upstream: `Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor`. -/
lemma hubbleConstant_deSitterScaleFactor {a₀ σ Λ : ℝ} {c : SpeedOfLight} (ha₀ : a₀ ≠ 0) (t : ℝ) :
    hubbleConstant (deSitterScaleFactor a₀ σ Λ c) t = σ * Real.sqrt (Λ / 3) * (c : ℝ) := by
  unfold hubbleConstant
  rw [deriv_deSitterScaleFactor]
  unfold deSitterScaleFactor
  have he := Real.exp_ne_zero (σ * Real.sqrt (Λ / 3) * (c : ℝ) * t)
  field_simp [ha₀, he]

/-- Upstream: `Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann`. -/
lemma deSitterScaleFactor_firstOrderFriedmann {a₀ σ Λ G : ℝ} {c : SpeedOfLight}
    (hΛ : 0 < Λ) (ha₀ : a₀ ≠ 0) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    FirstOrderFriedmann (deSitterScaleFactor a₀ σ Λ c) (fun _ => 0) 0 Λ G c t := by
  unfold FirstOrderFriedmann
  have hH := hubbleConstant_deSitterScaleFactor (σ := σ) (Λ := Λ) (c := c) ha₀ t
  unfold hubbleConstant at hH
  rw [hH]
  have hs : Real.sqrt (Λ / 3) ^ 2 = Λ / 3 := Real.sq_sqrt (by linarith)
  rcases hσ with rfl | rfl <;> linear_combination (c : ℝ) ^ 2 * hs

/-- Upstream: `Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_secondOrderFriedmann`. -/
lemma deSitterScaleFactor_secondOrderFriedmann {a₀ σ Λ G : ℝ} {c : SpeedOfLight}
    (hΛ : 0 < Λ) (ha₀ : a₀ ≠ 0) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    SecondOrderFriedmann (deSitterScaleFactor a₀ σ Λ c) (fun _ => 0) (fun _ => 0) Λ G c t := by
  unfold SecondOrderFriedmann
  rw [deriv_deriv_deSitterScaleFactor]
  unfold deSitterScaleFactor
  have he := Real.exp_ne_zero (σ * Real.sqrt (Λ / 3) * (c : ℝ) * t)
  have hdiv : a₀ * (σ * Real.sqrt (Λ / 3) * (c : ℝ)) * (σ * Real.sqrt (Λ / 3) * (c : ℝ)) *
      Real.exp (σ * Real.sqrt (Λ / 3) * (c : ℝ) * t) /
      (a₀ * Real.exp (σ * Real.sqrt (Λ / 3) * (c : ℝ) * t)) =
      (σ * Real.sqrt (Λ / 3) * (c : ℝ)) ^ 2 := by
    field_simp [ha₀, he]
  rw [hdiv]
  have hs : Real.sqrt (Λ / 3) ^ 2 = Λ / 3 := Real.sq_sqrt (by linarith)
  rcases hσ with rfl | rfl <;> linear_combination (c : ℝ) ^ 2 * hs

/-- Flat vacuum de Sitter FLRW model on `Set.univ`. Upstream: `Cosmology.FLRW.deSitter`. -/
noncomputable def FLRW.deSitter (a₀ σ Λ : ℝ) (c : SpeedOfLight) (ha₀ : 0 < a₀) : FLRW where
  I := Set.univ
  isOpen_I := isOpen_univ
  ordConnected_I := Set.ordConnected_univ
  a := deSitterScaleFactor a₀ σ Λ c
  a_pos _ _ := mul_pos ha₀ (Real.exp_pos _)
  differentiableOn_a := by
    unfold deSitterScaleFactor
    fun_prop
  differentiableOn_deriv_a := by
    rw [deriv_deSitterScaleFactor]
    fun_prop
  geometry := .Flat

/-- Upstream: `Cosmology.FLRW.friedmannSolution_deSitter`. -/
theorem FLRW.friedmannSolution_deSitter {a₀ σ Λ : ℝ} (G : ℝ) (c : SpeedOfLight)
    (hΛ : 0 < Λ) (ha₀ : 0 < a₀) (hσ : σ = 1 ∨ σ = -1) :
    (FLRW.deSitter a₀ σ Λ c ha₀).FriedmannSolution CosmicFluid.empty Λ G c :=
  ⟨fun t _ => deSitterScaleFactor_firstOrderFriedmann hΛ ha₀.ne' hσ t,
    fun t _ => deSitterScaleFactor_secondOrderFriedmann hΛ ha₀.ne' hσ t⟩

end CosmologyFLRW

/-! ## D. Bridges to `Simultaneity`, `BlackHole`, `KerrNewman` and `Cosmology` -/

namespace RelativityBridges

open Causality CosmologyFLRW

/-- Bridge: `Simultaneity.interval e < 0` iff `Bridges.toVec2 e` is `.timeLike` in Physlib. -/
theorem simultaneity_timelike_iff_causalCharacter (e : Simultaneity.Event) :
    Simultaneity.interval e < 0 ↔ causalCharacter (Bridges.toVec2 e) = .timeLike := by
  rw [Bridges.interval_eq_neg_minkowskiProduct, timeLike_iff_norm_sq_pos]
  constructor <;> (intro h; linarith)

/-- Bridge: Physlib's `properTime 0 (Bridges.toVec2 e)` is invariant under `Simultaneity.boost`,
and for timelike events its square equals `-Simultaneity.interval e`. -/
theorem simultaneity_properTime_boost_and_sq (v : Simultaneity.Velocity)
    (e : Simultaneity.Event) :
    properTime 0 (Bridges.toVec2 (Simultaneity.boost v e)) =
      properTime 0 (Bridges.toVec2 e) ∧
      (Simultaneity.interval e ≤ 0 →
        (properTime 0 (Bridges.toVec2 e)) ^ 2 = -Simultaneity.interval e) := by
  refine ⟨?_, fun hle => ?_⟩
  · rw [Bridges.boost_eq_boostMatrix_mulVec]
    have h0 : LorentzGroup.boostMatrix (0 : Fin 1) v.val *ᵥ (0 : Fin 1 ⊕ Fin 1 → ℝ) = 0 :=
      mulVec_zero _
    conv_lhs => rw [← h0]
    exact properTime_lorentzGroup_invariant (LorentzGroup.boost_mem 0 v.abs_lt_one) 0
      (Bridges.toVec2 e)
  · unfold properTime
    rw [sub_zero]
    rw [Bridges.interval_eq_neg_minkowskiProduct] at hle ⊢
    rw [neg_neg]
    exact Real.sq_sqrt (by linarith)

/-- Bridge: PhyslibAlpha's exterior Schwarzschild metric `S.gttOut r` equals
`(BlackHole.redshift S.rs r) ^ 2` for `S.rs ≤ r`. -/
theorem schwarzschild_gttOut_eq_redshift_sq (S : IncompressibleSphere) {r : ℝ}
    (hr : S.rs ≤ r) :
    S.gttOut r = (BlackHole.redshift S.rs r) ^ 2 := by
  have hrs : 0 < S.rs := div_pos (pow_pos S.Ra_pos 3) (pow_pos S.Rc_pos 2)
  unfold IncompressibleSphere.gttOut BlackHole.redshift
  exact (Real.sq_sqrt (BlackHole.one_sub_div_nonneg hrs hr)).symm

/-- Bridge: At `(a = 0, q = 0)` and `S.rs = BlackHole.schwarzschildRadius pc M`,
`KerrNewman.blStaticFactor pc M 0 0 r θ / r ^ 2` equals `S.gttOut r` for `r ≠ 0`, and vanishes
at `KerrNewman.outerHorizon pc M 0 0`. -/
theorem kerrNewman_blStaticFactor_eq_gttOut (pc : BlackHole.PhysicalConstants)
    (S : IncompressibleSphere) {M r θ : ℝ} (hM : 0 < M) (hr : r ≠ 0)
    (hrs : S.rs = BlackHole.schwarzschildRadius pc M) :
    KerrNewman.blStaticFactor pc M 0 0 r θ / r ^ 2 = S.gttOut r ∧
      S.gttOut (KerrNewman.outerHorizon pc M 0 0) = 0 := by
  refine ⟨?_, ?_⟩
  · unfold KerrNewman.blStaticFactor IncompressibleSphere.gttOut
    rw [hrs, ← KerrNewman.two_mul_gravRadius]
    field_simp [hr]
    ring
  · unfold IncompressibleSphere.gttOut
    rw [hrs, KerrNewman.outerHorizon_schwarzschild pc hM,
      div_self (BlackHole.schwarzschildRadius_pos pc hM).ne', sub_self]

/-- Bridge: `Unification.Cosmology.ConservedFLRW.continuity` is equivalent to Physlib's
`ContinuityEquation` whenever the scale factor `a` has Hubble parameter `U.H`. -/
theorem conservedFLRW_continuity_iff_physlib {pc : BlackHole.PhysicalConstants}
    (U : _root_.Unification.Cosmology.FLRWHistory pc)
    (ρ' : ℝ → ℝ) (hρ : ∀ t, HasDerivAt U.ρ (ρ' t) t)
    (a : ℝ → ℝ) (hH : ∀ t, hubbleConstant a t = U.H t) :
    (∀ t, ρ' t + 3 * U.H t * (U.ρ t + U.p t / pc.c ^ 2) = 0) ↔
      (∀ t, ContinuityEquation a U.ρ U.p ⟨pc.c, pc.hc⟩ t) := by
  refine forall_congr' fun t => ?_
  unfold ContinuityEquation
  rw [(hρ t).deriv, hH t]

/-- Bridge: Every globally expanding (`∀ t, 0 < hubbleConstant U.a t`) Physlib `FLRW` model on
`Set.univ` whose `CosmicFluid` has differentiable density `F.ρ` and solves
`U.FriedmannSolution F Λ pc.G ⟨pc.c, pc.hc⟩` canonically yields a
`Unification.Cosmology.ConservedFLRW pc` via `FLRW.FriedmannSolution.continuityEquation`. -/
noncomputable def conservedFLRW_of_friedmannSolution (pc : BlackHole.PhysicalConstants)
    (U : FLRW) (F : CosmicFluid) (Λ : ℝ)
    (hI : U.I = Set.univ)
    (hexp : ∀ t, 0 < hubbleConstant U.a t)
    (hHdiff : Differentiable ℝ (hubbleConstant U.a))
    (hρdiff : Differentiable ℝ F.ρ)
    (hsol : U.FriedmannSolution F Λ pc.G ⟨pc.c, pc.hc⟩) :
    _root_.Unification.Cosmology.ConservedFLRW pc where
  H := hubbleConstant U.a
  hH_pos := hexp
  H' := deriv (hubbleConstant U.a)
  hH_deriv t := (hHdiff t).hasDerivAt
  ρ := F.ρ
  p := F.p
  ρ' := deriv F.ρ
  hρ_deriv t := (hρdiff t).hasDerivAt
  continuity t := by
    have ht : t ∈ U.I := by rw [hI]; exact Set.mem_univ t
    exact hsol.continuityEquation pc.hG.ne' ht (hρdiff t)

theorem conservedFLRW_of_friedmannSolution_H (pc : BlackHole.PhysicalConstants)
    (U : FLRW) (F : CosmicFluid) (Λ : ℝ)
    (hI : U.I = Set.univ) (hexp : ∀ t, 0 < hubbleConstant U.a t)
    (hHdiff : Differentiable ℝ (hubbleConstant U.a)) (hρdiff : Differentiable ℝ F.ρ)
    (hsol : U.FriedmannSolution F Λ pc.G ⟨pc.c, pc.hc⟩) (t : ℝ) :
    (conservedFLRW_of_friedmannSolution pc U F Λ hI hexp hHdiff hρdiff hsol).H t =
      hubbleConstant U.a t := rfl

/-- Bridge: `Unification.Cosmology.deSitterHubble pc Λ` equals Physlib's
`hubbleConstant (deSitterScaleFactor a₀ 1 Λ ⟨pc.c, pc.hc⟩) t`, and
`Unification.Cosmology.deSitterRadius Λ` equals `pc.c` divided by that Hubble parameter. -/
theorem deSitterHubble_and_radius_eq_physlib (pc : BlackHole.PhysicalConstants)
    {a₀ Λ : ℝ} (ha₀ : a₀ ≠ 0) (hΛ : 0 < Λ) (t : ℝ) :
    _root_.Unification.Cosmology.deSitterHubble pc Λ =
      hubbleConstant (deSitterScaleFactor a₀ 1 Λ ⟨pc.c, pc.hc⟩) t ∧
    _root_.Unification.Cosmology.deSitterRadius Λ =
      pc.c / hubbleConstant (deSitterScaleFactor a₀ 1 Λ ⟨pc.c, pc.hc⟩) t := by
  have hH : _root_.Unification.Cosmology.deSitterHubble pc Λ =
      hubbleConstant (deSitterScaleFactor a₀ 1 Λ ⟨pc.c, pc.hc⟩) t := by
    rw [hubbleConstant_deSitterScaleFactor ha₀ t]
    unfold _root_.Unification.Cosmology.deSitterHubble
    dsimp only
    ring
  refine ⟨hH, ?_⟩
  rw [← hH, _root_.Unification.Cosmology.deSitterRadius_eq_c_div_hubble pc hΛ]

end RelativityBridges

end Unification.Physlib

#print axioms Unification.Physlib.Causality.minkowskiProduct_eq_timeComponent_spatialPart
#print axioms Unification.Physlib.Causality.minkowskiProduct_self_eq_sq_sub
#print axioms Unification.Physlib.Causality.minkowskiProduct_symm
#print axioms Unification.Physlib.Causality.minkowskiProduct_smul_left
#print axioms Unification.Physlib.Causality.minkowskiProduct_smul_right
#print axioms Unification.Physlib.Causality.minkowskiProduct_add_self
#print axioms Unification.Physlib.Causality.minkowskiProduct_mulVec_lorentzGroup
#print axioms Unification.Physlib.Causality.timeLike_iff_norm_sq_pos
#print axioms Unification.Physlib.Causality.lightLike_iff_norm_sq_zero
#print axioms Unification.Physlib.Causality.spaceLike_iff_norm_sq_neg
#print axioms Unification.Physlib.Causality.causalCharacter_invariant
#print axioms Unification.Physlib.Causality.causallyFollows_zero_iff
#print axioms Unification.Physlib.Causality.causallyFollows_zero_sub
#print axioms Unification.Physlib.Causality.norm_spatialPart_le_timeComponent_of_causallyFollows
#print axioms Unification.Physlib.Causality.sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows
#print axioms Unification.Physlib.Causality.sqrt_add_sqrt_le_sqrt_add_of_causallyFollows
#print axioms Unification.Physlib.Causality.eq_zero_of_timeComponent_of_spatialPart
#print axioms Unification.Physlib.Causality.minkowskiProduct_eq_iff_of_causallyFollows
#print axioms Unification.Physlib.Causality.sqrt_add_eq_iff_of_causallyFollows
#print axioms Unification.Physlib.Causality.properTime_pos_ofTimeLike
#print axioms Unification.Physlib.Causality.properTime_zero_ofLightLike
#print axioms Unification.Physlib.Causality.properTime_zero_ofSpaceLike
#print axioms Unification.Physlib.Causality.properTime_lorentzGroup_invariant
#print axioms Unification.Physlib.Causality.InstantaneousTwinParadox.ageGap_eq
#print axioms Unification.Physlib.Causality.InstantaneousTwinParadox.ageGap_nonneg
#print axioms Unification.Physlib.Causality.InstantaneousTwinParadox.ageGap_eq_zero_iff
#print axioms Unification.Physlib.IncompressibleSphere.one_sub_sq_div_sq_pos
#print axioms Unification.Physlib.IncompressibleSphere.cosChia_sq
#print axioms Unification.Physlib.IncompressibleSphere.cosChia_eq_cos_chia
#print axioms Unification.Physlib.IncompressibleSphere.cosChia_pos
#print axioms Unification.Physlib.IncompressibleSphere.cosChia_lt_one
#print axioms Unification.Physlib.IncompressibleSphere.rs_div_Ra
#print axioms Unification.Physlib.IncompressibleSphere.rs_lt_Ra
#print axioms Unification.Physlib.IncompressibleSphere.pressure_chia
#print axioms Unification.Physlib.IncompressibleSphere.pressure_zero_pos_iff
#print axioms Unification.Physlib.IncompressibleSphere.one_third_lt_cosChia_iff_rs
#print axioms Unification.Physlib.IncompressibleSphere.gttIn_Ra
#print axioms Unification.Physlib.IncompressibleSphere.grrIn_Ra
#print axioms Unification.Physlib.SpeedOfLight.val_pos
#print axioms Unification.Physlib.SpeedOfLight.val_ne_zero
#print axioms Unification.Physlib.CosmologyFLRW.SpatialGeometry.curvature_flat
#print axioms Unification.Physlib.CosmologyFLRW.deriv_hubbleConstant
#print axioms Unification.Physlib.CosmologyFLRW.deriv_firstOrderFriedmann
#print axioms Unification.Physlib.CosmologyFLRW.continuityEquation_of_friedmann
#print axioms Unification.Physlib.CosmologyFLRW.secondOrderFriedmann_of_continuityEquation
#print axioms Unification.Physlib.CosmologyFLRW.FLRW.FriedmannSolution.continuityEquation
#print axioms Unification.Physlib.CosmologyFLRW.density_scaling
#print axioms Unification.Physlib.CosmologyFLRW.density_scaling_dust
#print axioms Unification.Physlib.CosmologyFLRW.density_scaling_radiation
#print axioms Unification.Physlib.CosmologyFLRW.density_scaling_vacuum
#print axioms Unification.Physlib.CosmologyFLRW.deriv_deSitterScaleFactor
#print axioms Unification.Physlib.CosmologyFLRW.deriv_deriv_deSitterScaleFactor
#print axioms Unification.Physlib.CosmologyFLRW.hubbleConstant_deSitterScaleFactor
#print axioms Unification.Physlib.CosmologyFLRW.deSitterScaleFactor_firstOrderFriedmann
#print axioms Unification.Physlib.CosmologyFLRW.deSitterScaleFactor_secondOrderFriedmann
#print axioms Unification.Physlib.CosmologyFLRW.FLRW.friedmannSolution_deSitter
#print axioms Unification.Physlib.RelativityBridges.simultaneity_timelike_iff_causalCharacter
#print axioms Unification.Physlib.RelativityBridges.simultaneity_properTime_boost_and_sq
#print axioms Unification.Physlib.RelativityBridges.schwarzschild_gttOut_eq_redshift_sq
#print axioms Unification.Physlib.RelativityBridges.kerrNewman_blStaticFactor_eq_gttOut
#print axioms Unification.Physlib.RelativityBridges.conservedFLRW_continuity_iff_physlib
#print axioms Unification.Physlib.RelativityBridges.conservedFLRW_of_friedmannSolution_H
#print axioms Unification.Physlib.RelativityBridges.deSitterHubble_and_radius_eq_physlib
