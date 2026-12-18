import Unification.HilbertHydrodynamics.ObserverCoupling

/-!
# A partner can respond differently under identical detector histories

For any fixed finite prefix and the same initial partner state w,
place the difference in one of the next two modes. Both prefixes stay
identical for all times. The partner's first unmonitored amplitudes
eventually differ by nearly one. No detector appears in the coupled law.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts Filter Topology

theorem silent_below (k i : ℕ) (hi : i < k) (t : ℝ) :
    stream (stdBasis k) t i = 0 := by
  let x := stream (stdBasis k)
  have hx := stream_evolves (stdBasis k)
  induction i generalizing t with
  | zero =>
    have d (s : ℝ) : HasDerivAt (fun r => amplifier x 0 r * x r 0) 0 s := by
      simpa only [incoming, mul_zero] using amplified_deriv hx 0 s
    have h := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0
    have hz : x 0 0 = 0 := by rw [show x 0 = _ from stream_zero _, stdBasis_apply_ne hi.ne]
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'
  | succ i ih =>
    have d (s : ℝ) : HasDerivAt (fun r => amplifier x (i+1) r * x r (i+1)) 0 s := by
      have h : x s i = 0 := ih (by omega) s
      exact (amplified_deriv hx (i+1) s).congr_deriv (by
        change amplifier x (i+1) s * incoming (x s) (x s) (i+1) = 0
        rw [incoming, h, mul_zero, mul_zero])
    have h := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0
    have hz : x 0 (i+1) = 0 := by rw [show x 0 = _ from stream_zero _, stdBasis_apply_ne hi.ne]
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'

def encounter (w : l2) (k : ℕ) := mixPair (w + stdBasis k) (stdBasis k)

theorem encounter_start (w : l2) (k : ℕ) :
    (encounter w k).1 = w + (2:ℝ) • stdBasis k ∧ (encounter w k).2 = w := by
  simp [encounter, mixPair, two_smul, add_assoc]

theorem quiet_prefix (w : l2) (k : ℕ) (t : ℝ) (i : ℕ) (hi : i < k) :
    (coupled t (encounter w k)).1 i = w i ∧ (coupled t (encounter w k)).2 i = w i := by
  rw [encounter, coupled_mix]
  simp only [mixPair, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply,
    stdBasis_apply_ne hi.ne, silent_below k i hi, add_zero, sub_zero, and_self]

def prefixTrace (k : ℕ) (w : l2 × l2) (t : ℝ) (i : Fin k) : ℝ × ℝ :=
  ((coupled t w).1 i, (coupled t w).2 i)

theorem identical_pair_trace (w : l2) (k : ℕ) :
    prefixTrace k (encounter w k) = prefixTrace k (encounter w (k+1)) := by
  funext t i
  obtain ⟨a,b⟩ := quiet_prefix w k t i i.isLt
  obtain ⟨c,d⟩ := quiet_prefix w (k+1) t i (by omega)
  exact Prod.ext (a.trans c.symm) (b.trans d.symm)

theorem partner_difference (w : l2) (k : ℕ) :
    Tendsto (fun t => (coupled t (encounter w k)).2 k -
      (coupled t (encounter w (k+1))).2 k) atTop (𝓝 1) := by
  have hn (j i : ℕ) : 0 ≤ stdBasis j i := by
    simp only [stdBasis_apply]
    split <;> norm_num
  have h (j : ℕ) := (local_agreement (w + stdBasis j) (hn j) k).2
  have h0 : (w + stdBasis k) k - (w + stdBasis (k+1)) k = 1 := by
    simp only [lp.coeFn_add, Pi.add_apply, stdBasis_apply_self,
      stdBasis_apply_ne (Nat.lt_succ_self k).ne, add_zero]
    ring
  have a := (h k).sub (h (k+1))
  rw [h0] at a
  exact a

theorem partner_not_from_prefix (w : l2) (k : ℕ)
    (D : (ℝ → Fin k → ℝ × ℝ) → ℝ → l2) :
    ∃ z : l2 × l2, z.2 = w ∧ ∃ᶠ t in atTop, D (prefixTrace k z) t ≠ (coupled t z).2 := by
  by_contra! h
  have a := h (encounter w k) (encounter_start w k).2
  have b := h (encounter w (k+1)) (encounter_start w (k+1)).2
  rw [identical_pair_trace] at a
  have he : (fun t => (coupled t (encounter w k)).2 k -
      (coupled t (encounter w (k+1))).2 k) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [a,b] with t ha hb
    rw [← ha, ← hb, sub_self]
  exact one_ne_zero (tendsto_nhds_unique ((partner_difference w k).congr' he) tendsto_const_nhds)

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.silent_below
#print axioms HilbertSpine.Harmonic.encounter_start
#print axioms HilbertSpine.Harmonic.quiet_prefix
#print axioms HilbertSpine.Harmonic.identical_pair_trace
#print axioms HilbertSpine.Harmonic.partner_difference
#print axioms HilbertSpine.Harmonic.partner_not_from_prefix
