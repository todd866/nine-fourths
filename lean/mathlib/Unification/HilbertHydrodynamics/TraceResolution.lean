import Unification.HilbertHydrodynamics.DistantPulse
import Unification.HilbertHydrodynamics.WindowEstimate

/-!
# Exact observability and the obstruction at any fixed error tolerance

A distant pulse can have arbitrarily little influence on the measured
energy, uniformly over the whole future. This includes the part after
any fixed comparison window. Even with the total energy specified,
no decoder is uniformly accurate under bounded measurement errors.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts Filter Topology Set

theorem distant_invisible {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ≥ 0, |firstTrace (distant n) t - firstTrace (stdBasis 0) t| < ε := by
  have ready : Prepared (stdBasis 0) := by
    refine ⟨fun i => ?_, by simp⟩
    simp only [stdBasis_apply]
    split <;> norm_num
  obtain ⟨T,ht,hz⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((trace_vanishes ready).eventually (gt_mem_nhds (half_pos hε)))).exists
  have decay : Tendsto (fun n : ℕ => 16 * Real.exp (16*T) * (1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (16 * Real.exp (16*T))
  filter_upwards [decay.eventually (gt_mem_nhds (half_pos hε))] with n hn
  suffices ∀ t ≥ 0, |firstTrace (distant n) t - firstTrace (stdBasis 0) t| < 2*(ε/2) by
    simpa only [show 2*(ε/2) = ε by ring] using this
  apply extend_window (distant_ready n).1 ready ht hz
  intro t h
  have hu : ‖distant n‖ ≤ 2 := by nlinarith [(distant_ready n).2]
  have hv : ‖stdBasis 0‖ ≤ 2 := by rw [basis_length]; norm_num
  have hmono := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 16))
  exact (window_locality hu hv n (distant_agree n) h.1).trans_lt
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by norm_num : (0:ℝ) ≤ 16))
      (by positivity : (0:ℝ) ≤ (1/2 : ℝ)^n)).trans_lt hn)

theorem trace_resolution {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : l2, Prepared u ∧ Prepared v ∧ ‖u‖ ^ 2 = 2 ∧ ‖v‖ ^ 2 = 2 ∧ 1 ≤ dist u v ∧
      (∀ t ≥ 0, |firstTrace u t - firstTrace v t| < ε) ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → ∃ t ∈ Ioo a b, firstTrace u t ≠ firstTrace v t := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (distant_invisible (half_pos hε))
  obtain ⟨hu, eu⟩ := distant_ready n
  obtain ⟨hv, ev⟩ := distant_ready (n+1)
  have sep := distant_separation n
  have ne : distant n ≠ distant (n+1) := dist_pos.mp (lt_of_lt_of_le zero_lt_one sep)
  refine ⟨_, _, hu, hv, eu, ev, sep, ?_, fun _ _ ha hab => trace_distinguishes hu hv ne ha hab⟩
  intro t ht
  have a := abs_lt.mp (hn n le_rfl t ht)
  have b := abs_lt.mp (hn (n+1) (Nat.le_succ n) t ht)
  rw [abs_lt]
  constructor <;> linarith

theorem decoder_floor (D : (ℝ → ℝ) → l2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : l2) (z : ℝ → ℝ), Prepared x ∧ ‖x‖ ^ 2 = 2 ∧
      (∀ t ≥ 0, |firstTrace x t - z t| < ε) ∧ 1/2 ≤ dist (D z) x := by
  obtain ⟨u,v,hu,hv,eu,ev,sep,close,_⟩ := trace_resolution hε
  by_cases h : 1/2 ≤ dist (D (firstTrace v)) u
  · exact ⟨u, firstTrace v, hu, eu, close, h⟩
  refine ⟨v, firstTrace v, hv, ev, fun t _ => by simpa using hε, ?_⟩
  have triangle := dist_triangle u (D (firstTrace v)) v
  rw [dist_comm u (D (firstTrace v))] at triangle
  linarith

theorem detector_limit (g : ℝ → ℝ → ℝ) (hg : ∀ t ≥ 0, ∀ a b, |g t a - g t b| ≤ |a-b|)
    (D : (ℝ → ℝ) → l2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : l2) (z : ℝ → ℝ), Prepared x ∧ ‖x‖ ^ 2 = 2 ∧
      (∀ t ≥ 0, |g t (firstTrace x t) - z t| < ε) ∧ 1/2 ≤ dist (D z) x := by
  obtain ⟨x,z,hx,he,hz,hd⟩ := decoder_floor (fun y => D (fun t => g t (y t))) hε
  exact ⟨x, fun t => g t (z t), hx, he,
    fun t ht => (hg t ht _ _).trans_lt (hz t ht), hd⟩

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.distant_invisible
#print axioms HilbertSpine.Harmonic.trace_resolution
#print axioms HilbertSpine.Harmonic.decoder_floor
#print axioms HilbertSpine.Harmonic.detector_limit
