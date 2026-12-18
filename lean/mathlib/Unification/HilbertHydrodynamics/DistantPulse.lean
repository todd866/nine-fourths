import Unification.HilbertHydrodynamics.WindowReadout

/-!
# Equal-energy states with a movable pulse

The fundamental carries one unit of energy. The other unit can be
placed beyond any specified prefix.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts Filter Topology Set
open scoped RealInnerProductSpace

def distant (n : ℕ) : l2 := stdBasis 0 + stdBasis (n+1)

theorem basis_length (n : ℕ) : ‖stdBasis n‖ = 1 := by
  rw [stdBasis, lp.norm_single (by norm_num)]
  simp

theorem distant_ready (n : ℕ) : Prepared (distant n) ∧ ‖distant n‖ ^ 2 = 2 := by
  constructor
  · constructor
    · intro j
      simp only [distant, lp.coeFn_add, Pi.add_apply, stdBasis_apply]
      split <;> split <;> norm_num
    · simp only [distant, lp.coeFn_add, Pi.add_apply, stdBasis_apply_self,
        stdBasis_apply_ne (Nat.succ_ne_zero n).symm, add_zero, zero_lt_one]
  · have h : ⟪stdBasis 0, stdBasis (n+1)⟫ = 0 := by
      rw [stdBasis, lp.inner_single_left, stdBasis_apply_ne (Nat.succ_ne_zero n).symm]
      simp
    rw [distant, norm_add_sq_real, h, basis_length, basis_length]
    norm_num

theorem distant_agree (n : ℕ) (i : ℕ) (hi : i < n) :
    distant n i = stdBasis 0 i := by
  simp only [distant, lp.coeFn_add, Pi.add_apply, stdBasis_apply_ne (show i ≠ n+1 by omega),
    add_zero]

theorem distant_separation (n : ℕ) : 1 ≤ dist (distant n) (distant (n+1)) := by
  rw [dist_eq_norm]
  refine le_trans ?_ (entry_le _ (n+1))
  simp only [lp.coeFn_sub, Pi.sub_apply, distant, lp.coeFn_add, Pi.add_apply,
    stdBasis_apply_self, stdBasis_apply_ne (show n+1 ≠ n+1+1 by omega)]
  simp

theorem trace_one (u : l2) (t : ℝ) : modeCut 1 (stream u t) = firstTrace u t := by
  rw [show (1:ℕ) = 0+1 from rfl, modeCut_succ, modeCut_zero, zero_add, firstTrace]

theorem trace_falls {u : l2} (hu : Prepared u) : AntitoneOn (firstTrace u) (Ici 0) := by
  simpa only [Nat.zero_add, trace_one] using
    cut_decreases (stream_evolves u) (by rw [stream_zero]; exact hu.1) 0

theorem trace_vanishes {u : l2} (hu : Prepared u) :
    Tendsto (firstTrace u) atTop (𝓝 0) := by
  simpa only [trace_one] using
    continuous_cut_escape (stream_evolves u) (by rw [stream_zero]; exact hu.1) 1

theorem extend_window {u v : l2} (hu : Prepared u) (hv : Prepared v)
    {T δ : ℝ} (ht : 0 ≤ T) (hz : firstTrace v T < δ)
    (he : ∀ t ∈ Icc 0 T, |firstTrace u t - firstTrace v t| < δ) :
    ∀ t ≥ 0, |firstTrace u t - firstTrace v t| < 2*δ := by
  intro t h
  have hd : 0 < δ := (sq_nonneg _).trans_lt hz
  rcases le_total t T with hle | hge
  · exact (he t ⟨h,hle⟩).trans (by linarith)
  have h₁ := trace_falls hu ht h hge
  have h₂ := trace_falls hv ht h hge
  have h₃ := (abs_lt.mp (he T ⟨ht,le_rfl⟩)).2
  have a : 0 ≤ firstTrace u t := sq_nonneg _
  have b : 0 ≤ firstTrace v t := sq_nonneg _
  rw [abs_lt]
  constructor <;> linarith

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.basis_length
#print axioms HilbertSpine.Harmonic.distant_ready
#print axioms HilbertSpine.Harmonic.distant_agree
#print axioms HilbertSpine.Harmonic.distant_separation
#print axioms HilbertSpine.Harmonic.trace_one
#print axioms HilbertSpine.Harmonic.trace_falls
#print axioms HilbertSpine.Harmonic.trace_vanishes
#print axioms HilbertSpine.Harmonic.extend_window
