import Unification.HilbertHydrodynamics.RadialControl
import Unification.HilbertHydrodynamics.TransferBarrier

/-!
# A common time parameter and the flux through every finite cut
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts Set

def modeCut (m : ℕ) (u : l2) : ℝ := ∑ i ∈ Finset.range m, u i ^ 2

theorem modeCut_zero (u : l2) : modeCut 0 u = 0 := Finset.sum_range_zero _

theorem modeCut_succ (m : ℕ) (u : l2) :
    modeCut (m+1) u = modeCut m u + u m ^ 2 := Finset.sum_range_succ _ _

theorem modeCut_nonneg (m : ℕ) (u : l2) : 0 ≤ modeCut m u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem entry_deriv {x : ℝ → l2} (hx : Evolves x) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => x s i) (incoming (x t) (x t) i - x t i * x t (i+1)) t := by
  let P := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i
  exact P.hasFDerivAt.comp_hasDerivAt t (hx t)

theorem next_deriv {x : ℝ → l2} (hx : Evolves x) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => x s (i+1)) (x t i ^ 2 - x t (i+1) * x t (i+2)) t := by
  rw [sq]
  exact entry_deriv hx (i+1) t

theorem forward_nonneg {x : ℝ → l2} (hx : Evolves x) (ha : ∀ i, 0 ≤ x 0 i)
    {t : ℝ} (ht : 0 ≤ t) (i : ℕ) : 0 ≤ x t i := by
  apply remains_nonneg (fun s => x s i) (fun s => x s (i+1)) (fun s => incoming (x s) (x s) i)
    _ _ (entry_deriv hx i) (ha i) ht
  · exact continuous_iff_continuousAt.mpr fun s => (entry_deriv hx (i+1) s).continuousAt
  · intro s
    cases i with
    | zero => exact le_rfl
    | succ j => exact mul_self_nonneg (x s j)

theorem cut_flux {x : ℝ → l2} (hx : Evolves x) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => modeCut (m+1) (x s)) (-2 * (x t m ^ 2) * x t (m+1)) t := by
  induction m with
  | zero =>
    simp only [modeCut_succ, modeCut_zero, zero_add]
    refine ((entry_deriv hx 0 t).fun_pow 2).congr_deriv ?_
    simp only [incoming]
    norm_num
    ring
  | succ i ih =>
    have h := ih.add ((next_deriv hx i t).fun_pow 2)
    simp only [modeCut_succ] at h ⊢
    exact h.congr_deriv (by norm_num; ring)

theorem cut_decreases {x : ℝ → l2} (hx : Evolves x) (ha : ∀ i, 0 ≤ x 0 i)
    (m : ℕ) : AntitoneOn (fun s => modeCut (m+1) (x s)) (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact fun t _ => (cut_flux hx m t).continuousAt.continuousWithinAt
  · exact fun t _ => (cut_flux hx m t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(cut_flux hx m t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (sq_nonneg _)) (forward_nonneg hx ha (interior_subset ht) _)

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.modeCut_zero
#print axioms HilbertSpine.Harmonic.modeCut_succ
#print axioms HilbertSpine.Harmonic.modeCut_nonneg
#print axioms HilbertSpine.Harmonic.entry_deriv
#print axioms HilbertSpine.Harmonic.next_deriv
#print axioms HilbertSpine.Harmonic.forward_nonneg
#print axioms HilbertSpine.Harmonic.cut_flux
#print axioms HilbertSpine.Harmonic.cut_decreases
