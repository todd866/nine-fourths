import Unification.HilbertHydrodynamics.LadderFlow
import Unification.HilbertHydrodynamics.BondEstimate

/-!
# The original gate with adjustable strength

Conjugating the original full cycle by amplitude scaling preserves the
norm. The intermediate state after the even bonds also has that norm.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts

def firstLayer (u : l2) : l2 :=
  (pair_onto ((inside_energy _ _).mpr (pair_energy u))).choose

theorem first_pairs (u : l2) : pairModes (firstLayer u) = inside (pairModes u) :=
  (pair_onto ((inside_energy _ _).mpr (pair_energy u))).choose_spec

theorem first_norm (u : l2) : ‖firstLayer u‖ = ‖u‖ := by
  have e := pair_energy (firstLayer u)
  rw [first_pairs, inside_energy] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (e.unique (pair_energy _))

def adjust (F : l2 → l2) (h : ℝ) (u : l2) : l2 :=
  if h = 0 then u else h⁻¹ • F (h • u)

def scaledStep := adjust hilbertCycle

theorem adjust_eq {h : ℝ} (hh : 0 < h) (F : l2 → l2) (u : l2) :
    h • adjust F h u = F (h • u) := by
  rw [adjust, ite_eq_right hh.ne', smul_inv_smul₀ hh.ne']

theorem adjust_norm {F : l2 → l2} (hn : ∀ u, ‖F u‖ = ‖u‖) (h : ℝ) (u : l2) :
    ‖adjust F h u‖ = ‖u‖ := by
  by_cases hh : h = 0
  · simp [adjust, hh]
  rw [adjust, ite_eq_right hh, norm_smul, hn, norm_smul, norm_inv, inv_mul_cancel_left₀
    (norm_ne_zero_iff.mpr hh)]

theorem scaled_one (u : l2) : scaledStep 1 u = hilbertCycle u := by
  simp [scaledStep, adjust]

theorem scaled_norm (h : ℝ) (u : l2) : ‖scaledStep h u‖ = ‖u‖ :=
  adjust_norm (fun v => orbit_norm v 1) h u

theorem scaled_repeat (h : ℝ) (u : l2) (n : ℕ) :
    ‖(scaledStep h)^[n] u‖ = ‖u‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', scaled_norm, ih]

theorem scaled_pairs {h : ℝ} (hh : 0 < h) (x : l2) :
    ∃ y : l2, ‖y‖ = ‖x‖ ∧
      (∀ j, Bond h (x (2*j)) (x (2*j+1)) (y (2*j)) (y (2*j+1))) ∧
      scaledStep h x 0 = y 0 ∧
      ∀ j, Bond h (y (2*j+1)) (y (2*j+2)) (scaledStep h x (2*j+1)) (scaledStep h x (2*j+2)) := by
  let y := adjust firstLayer h x
  have hy : pairModes (h • y) = inside (pairModes (h • x)) := by
    rw [show h • y = firstLayer (h • x) from adjust_eq hh _ _, first_pairs]
  have hz : pairModes (h • scaledStep h x) = across (pairModes (h • y)) := by
    rw [scaledStep, adjust_eq hh, cycle_pairs, hy]
    rfl
  refine ⟨y, adjust_norm first_norm h x, fun j => (congrFun hy j).symm, ?_, ?_⟩
  · apply mul_left_cancel₀ hh.ne'
    exact congrArg Prod.fst (congrFun hz 0)
  · intro j
    rw [show 2*j+2 = 2*(j+1) by omega]
    apply Prod.ext
    · exact (congrArg Prod.snd (congrFun hz j)).symm
    · exact (congrArg Prod.fst (congrFun hz (j+1))).symm

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.first_pairs
#print axioms HilbertSpine.Harmonic.first_norm
#print axioms HilbertSpine.Harmonic.adjust_eq
#print axioms HilbertSpine.Harmonic.adjust_norm
#print axioms HilbertSpine.Harmonic.scaled_one
#print axioms HilbertSpine.Harmonic.scaled_norm
#print axioms HilbertSpine.Harmonic.scaled_repeat
#print axioms HilbertSpine.Harmonic.scaled_pairs
