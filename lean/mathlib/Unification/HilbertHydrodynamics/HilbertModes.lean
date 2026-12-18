import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Unification.InfiniteWhole
import Unification.OnsagerFlux

/-!
The Fourier law in InfiniteWhole acts on finitely supported fields.
OnsagerFlux takes functions with a square-summability hypothesis. Both
descriptions use the same coefficients here. The trilinear law is only
transported on its original domain. No bounded extension to ℓ² is presumed.
-/

noncomputable section
namespace HilbertSpine

open Filter Unification Unification.OnsagerFlux Unification.RecordAnomalyD
open Unification.InfiniteWhole
open scoped Topology ENNReal

abbrev Wave := WaveVecD 3
abbrev Mode := EuclideanSpace ℂ (Fin 3)
abbrev Field := lp (fun _ : Wave => Mode) 2

/-- Use Euclidean norm within each mode, then the Hilbert sum over the lattice. -/
def coeff (u : Field) : InfField 3 := fun k j => u k j

theorem mode_norm (u : Field) (k : Wave) : modeNorm (coeff u k) = ‖u k‖ := by
  simp only [modeNorm, coeff, EuclideanSpace.norm_eq, Complex.normSq_eq_norm_sq]

theorem energy (u : Field) :
    HasSum (fun k => modeNorm (coeff u k) ^ 2) (‖u‖ ^ 2) := by
  simpa [mode_norm] using lp.hasSum_norm (p := 2) (by norm_num) u

theorem square (u : Field) : IsSquareSummable (coeff u) :=
  (energy u).summable

/-- Conversely every field satisfying the library hypothesis gives a unique Hilbert vector. -/
theorem of_square (f : InfField 3) (hf : IsSquareSummable f) :
    ∃! u : Field, coeff u = f := by
  let g : Wave → Mode := fun k => WithLp.toLp 2 (f k)
  have hg : Memℓp g 2 := by
    apply memℓp_gen
    have hnorm (k : Wave) : ‖g k‖ = modeNorm (f k) := by
      simp only [EuclideanSpace.norm_eq, modeNorm, Complex.normSq_eq_norm_sq, g]
    simpa [hnorm] using (show Summable (fun k => modeNorm (f k) ^ 2) from hf)
  refine ⟨⟨g, hg⟩, rfl, ?_⟩
  intro v hv
  apply lp.ext
  funext k
  apply PiLp.ext
  intro j
  exact congrFun (congrFun hv k) j

/-- Coefficient inclusion, without using the sup norm on triples. -/
def core : FullModeField →ₗ[ℂ] Field where
  toFun f := ⟨fun k => WithLp.toLp 2 (f k), by
    apply memℓp_gen
    apply summable_of_ne_finset_zero (s := f.support)
    intro k hk
    rw [Finsupp.notMem_support_iff.mp hk]
    simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coeff_core (f : FullModeField) : coeff (core f) = f := rfl

theorem core_injective : Function.Injective core := by
  intro f g h
  exact Finsupp.ext (congrFun (congrArg coeff h))

def physical (u : Field) := IsIncompInf (coeff u) ∧ IsRealInf (coeff u)

/-- Real linearity is essential for the Fourier reality constraint. -/
def sol : FullSolenoidalRealSpace →ₗ[ℝ] Field :=
  (core.restrictScalars ℝ).comp FullSolenoidalRealSpace.subtype

theorem sol_physical (f : FullSolenoidalRealSpace) : physical (sol f) := f.property

/-- Even an algebraic extension that agrees on the physical core cannot have
finite separated-product border rank. This does not assert existence or continuity. -/
theorem extension_rank (L : TrilinearLaw Field Field Field)
    (h : ∀ a b c, L (sol a) (sol b) (sol c) = fullTriadLaw a b c) (r : ℕ) :
    ¬ HasBorderRankLe r L := by
  intro hr
  have res : IsRestriction fullTriadLaw L := ⟨sol, sol, sol, fun a b c => (h a b c).symm⟩
  exact fullTriadLaw_no_finite_borderRank r (HasBorderRankLe.of_restriction res hr)

/-- Exactly the cubes used by OnsagerFlux, in the order of the finite-subset filter. -/
theorem cubes_exhaust : Tendsto (cubeFinset 3) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  refine (eventually_ge_atTop (s.sup fun k => ⌈waveNorm k⌉₊)).mono ?_
  intro n hn k hk
  apply mem_cubeFinset_of_waveNorm_le
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Finset.le_sup
    (f := fun k => ⌈waveNorm k⌉₊) hk).trans hn))

def cut (n : ℕ) (u : Field) : Field :=
  ∑ k ∈ cubeFinset 3 n, lp.single 2 k (u k)

theorem cut_coeff (n : ℕ) (u : Field) (k : Wave) :
    coeff (cut n u) k = if k ∈ cubeFinset 3 n then coeff u k else 0 := by
  have hc : cut n u k = if k ∈ cubeFinset 3 n then u k else 0 := by
    simp only [cut, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
  unfold coeff
  rw [hc]
  split <;> rfl

theorem cut_tendsto (u : Field) : Tendsto (fun n => cut n u) atTop (𝓝 u) :=
  (lp.hasSum_single (by norm_num) u).comp cubes_exhaust

theorem cut_error (u : Field) (n : ℕ) :
    ‖u - cut n u‖ ^ 2 = ‖u‖ ^ 2 - ∑ k ∈ cubeFinset 3 n, modeNorm (coeff u k) ^ 2 := by
  simpa [cut, mode_norm] using
    lp.norm_compl_sum_single (p := 2) (by norm_num) u (cubeFinset 3 n)

/-- The same symmetric cube as a truncation for the older 3D API. -/
def triCube (n : ℕ) : Triads.Truncation where
  K := (cubeTrunc 3 n).K
  neg_mem := (cubeTrunc 3 n).neg_mem

theorem cut_in_core {u : Field} (hu : physical u) (n : ℕ) :
    cut n u ∈ Set.range sol := by
  let f : Triads.SolenoidalRealSpace (triCube n) :=
    ⟨restrictCube n (coeff u), restrictCube_isIncomp n hu.1, restrictCube_isReal n hu.2⟩
  refine ⟨embedFullSol (triCube n) f, ?_⟩
  apply lp.ext
  funext k
  apply PiLp.ext
  intro j
  change embedFullMode (triCube n) f.val k j = coeff (cut n u) k j
  rw [embedFullMode_apply, cut_coeff]
  change (if h : k ∈ cubeFinset 3 n then coeff u k else (0 : VecD 3)) j = _
  split <;> rfl

theorem coordinate_continuous (k : Wave) (j : Fin 3) :
    Continuous (fun u : Field => coeff u k j) := by
  have he : Continuous (fun u : Field => u k) :=
    (lp.evalCLM ℂ (fun _ : Wave => Mode) 2 k).continuous
  exact (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) j).continuous.comp he

/-- The physically admissible part of the Hilbert space is precisely the
closure of the real, incompressible core. -/
theorem physical_iff_closure (u : Field) :
    physical u ↔ u ∈ closure (Set.range sol) := by
  constructor
  · intro hu
    exact mem_closure_of_tendsto (cut_tendsto u) (.of_forall (cut_in_core hu))
  intro hu
  constructor
  · intro k
    have hc : Continuous (fun v : Field => kDot k (coeff v k)) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (coordinate_continuous k j)
    exact closure_minimal (s := Set.range sol)
      (t := {v | kDot k (coeff v k) = 0})
      (by rintro _ ⟨a, rfl⟩; exact (sol_physical a).1 k)
      (isClosed_eq hc continuous_const) hu
  · intro k
    funext j
    exact closure_minimal (s := Set.range sol)
      (t := {v | coeff v (-k) j = star (coeff v k j)})
      (by rintro _ ⟨a, rfl⟩; exact congrFun ((sol_physical a).2 k) j)
      (isClosed_eq (coordinate_continuous (-k) j) (coordinate_continuous k j).star) hu

end HilbertSpine

#print axioms HilbertSpine.mode_norm
#print axioms HilbertSpine.energy
#print axioms HilbertSpine.square
#print axioms HilbertSpine.of_square
#print axioms HilbertSpine.coeff_core
#print axioms HilbertSpine.core_injective
#print axioms HilbertSpine.sol_physical
#print axioms HilbertSpine.extension_rank
#print axioms HilbertSpine.cubes_exhaust
#print axioms HilbertSpine.cut_coeff
#print axioms HilbertSpine.cut_tendsto
#print axioms HilbertSpine.cut_error
#print axioms HilbertSpine.cut_in_core
#print axioms HilbertSpine.coordinate_continuous
#print axioms HilbertSpine.physical_iff_closure
