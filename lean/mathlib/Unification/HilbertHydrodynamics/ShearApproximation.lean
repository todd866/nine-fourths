import Unification.HilbertHydrodynamics.ShearCoupled
import Unification.HilbertHydrodynamics.ShearCut
import Unification.HilbertHydrodynamics.ShearTruncated

/-!
# The cut exponential gives genuine Galerkin solutions

A cube of radius 2n retains exactly the band indices from -n to n.
We project both the initial state and the fluid part of the velocity.
This implements the missing neighbours at the cutoff without imposing
periodic boundary conditions on the band index.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PhaseCascade Unification.OnsagerFlux

abbrev BandState := Band × ℝ × ℝ

theorem cube_band {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    R j ∈ (triCube (2*n)).K ↔ |j| ≤ (n : ℤ) := by
  change R j ∈ cubeFinset 3 (2*n) ↔ _
  rw [mem_cubeFinset, abs_le]
  constructor
  · intro h
    have hz := h 2
    simp [R] at hz
    omega
  · intro hj k
    fin_cases k <;> simp [R] <;> omega

theorem cube_carrier {n : ℕ} (hn : 1 ≤ n) :
    carrier ∈ (triCube (2*n)).K := by
  change carrier ∈ cubeFinset 3 (2*n)
  rw [mem_cubeFinset]
  intro k
  fin_cases k <;> simp [carrier]; omega

def approximation (b g ω γ : ℝ) (z : BandState) (n : ℕ) (t : ℝ) : BandState :=
  NormedSpace.exp (t • ((stateCut n).comp (bandGenerator b g ω γ))) (stateCut n z)

variable (b g ω γ : ℝ) (z : BandState) (n : ℕ)

theorem approximation_zero :
    approximation b g ω γ z n 0 = stateCut n z := by
  simp [approximation, NormedSpace.exp_zero]

theorem approximation_deriv (t : ℝ) :
    HasDerivAt (approximation b g ω γ z n)
      (stateCut n (bandGenerator b g ω γ (approximation b g ω γ z n t))) t :=
  (ContinuousLinearMap.apply ℝ BandState (stateCut n z)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' ((stateCut n).comp (bandGenerator b g ω γ)) t)

theorem approximation_components (t : ℝ) :
    let v := approximation b g ω γ z n
    (∀ j : ℤ, HasDerivAt (fun s => (v s).1 j)
      (if |j| ≤ (n : ℤ) then b * ((v t).1 (j-1) - (v t).1 (j+1)) -
        g * (v t).2.2 * (if j = 1 then 1 else 0) else 0) t) ∧
    HasDerivAt (fun s => (v s).2.1) (v t).2.2 t ∧
    HasDerivAt (fun s => (v s).2.2)
      (2 * g * ((v t).1 1) - ω^2 * (v t).2.1 - γ * (v t).2.2) t := by
  let v := approximation b g ω γ z n
  let X := ContinuousLinearMap.fst ℝ Band (ℝ × ℝ)
  let Y := ContinuousLinearMap.snd ℝ Band (ℝ × ℝ)
  let Q := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp Y
  let P := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp Y
  have hd := approximation_deriv b g ω γ z n t
  have ha := bandGenerator_apply b g ω γ (v t).1 (v t).2.1 (v t).2.2
  change bandGenerator b g ω γ (approximation b g ω γ z n t) = _ at ha
  rw [ha, stateCut_apply] at hd
  refine ⟨?_, Q.hasFDerivAt.comp_hasDerivAt t hd, P.hasFDerivAt.comp_hasDerivAt t hd⟩
  intro j
  have d := ((bandRead j).comp X).hasFDerivAt.comp_hasDerivAt t hd
  change HasDerivAt (fun s => (v s).1 j)
    (bandCut n (b • (bandShift (-1) (v t).1 - bandShift 1 (v t).1) -
      (g * (v t).2.2) • tooth) j) t at d
  rw [bandCut_apply] at d
  rw [← tooth_at, sub_eq_add_neg j 1]
  exact d

theorem approximation_support (hn : 1 ≤ n) (j : ℤ) (t : ℝ)
    (hj : R j ∉ (triCube (2*n)).K) : (approximation b g ω γ z n t).1 j = 0 := by
  have hout := mt (cube_band hn j).mpr hj
  have hd (s : ℝ) : HasDerivAt (fun r => (approximation b g ω γ z n r).1 j) 0 s := by
    simpa only [ite_eq_right hout] using (approximation_components b g ω γ z n s).1 j
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  change (approximation b g ω γ z n t).1 j = (approximation b g ω γ z n 0).1 j at h
  rw [h, approximation_zero]
  change bandCut n z.1 j = 0
  rw [bandCut_apply, ite_eq_right hout]

theorem approximation_galerkin (hn : 1 ≤ n) :
    let v := approximation b g ω γ z n
    let T := triCube (2*n)
    GlobalGalerkin T g ω γ (fun t => bandField T b (v t).1)
      (fun t => (v t).2.1) (fun t => (v t).2.2) := by
  have h1 := (cube_band hn 1).mpr (by simp; omega)
  refine truncated_galerkin (triCube (2*n)) (cube_carrier hn) h1
    (x := fun t => (approximation b g ω γ z n t).1) (approximation_support b g ω γ z n hn)
    ?_ (fun t => (approximation_components b g ω γ z n t).2.1)
    (fun t => (approximation_components b g ω γ z n t).2.2)
  intro j t
  simpa only [cube_band hn] using (approximation_components b g ω γ z n t).1 j

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.cube_band
#print axioms HilbertSpine.ShearSector.cube_carrier
#print axioms HilbertSpine.ShearSector.approximation_zero
#print axioms HilbertSpine.ShearSector.approximation_deriv
#print axioms HilbertSpine.ShearSector.approximation_components
#print axioms HilbertSpine.ShearSector.approximation_support
#print axioms HilbertSpine.ShearSector.approximation_galerkin
