import Unification.HilbertHydrodynamics.PrimeFlow
import Unification.HilbertHydrodynamics.Bath

/-!
# Recurrence of the whole Fourier state

For the diagonal dynamics there is one sequence of times tending to
infinity on which every fixed field returns in energy norm. The speed
of convergence may depend on the field. This is strong convergence,
with no claim of operator-norm convergence. A continuous readout inherits
recurrence. There is no conclusion here for nonlinear or damped flows.
-/

noncomputable section
namespace HilbertSpine.FieldReturn

open Filter PrimeFlow
open scoped Topology

/-- The same sequence works for every fixed square-summable field. -/
theorem strong_return (ω : Wave → ℝ) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      ∀ u : Field, Tendsto (fun n => flow ω (τ n) u) atTop (𝓝 u) := by
  obtain ⟨τ, hτ, hp⟩ := Bath.phase_recurrence ω
  refine ⟨τ, hτ, fun u => ?_⟩
  let f (n : ℕ) (k : Wave) := ‖phase ω (τ n) k • u k - u k‖ ^ 2
  have hs : Summable (fun k => ‖u k‖ ^ 2) := by
    simpa only [mode_norm] using (energy u).summable
  have hlim (k : Wave) : Tendsto (fun n => f n k) atTop (𝓝 0) := by
    have h : Tendsto (fun n => phase ω (τ n) k) atTop (𝓝 1) := hp k
    have ht : Tendsto (fun n => phase ω (τ n) k • u k - u k) atTop (𝓝 (0 : Mode)) := by
      simpa using (h.smul_const (u k)).sub_const (u k)
    simpa [f] using ht.norm.pow 2
  have hb (n : ℕ) (k : Wave) : ‖f n k‖ ≤ 4 * ‖u k‖ ^ 2 := by
    have he := norm_sub_le (phase ω (τ n) k • u k) (u k)
    rw [norm_smul, phase_norm, one_mul] at he
    unfold f
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by ring)
  have ht : Tendsto (fun n => ∑' k, f n k) atTop (𝓝 (∑' _k : Wave, (0 : ℝ))) :=
    tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0)
      (hs.mul_left 4) hlim (Eventually.of_forall hb)
  have he (n : ℕ) : (∑' k, f n k) = ‖flow ω (τ n) u - u‖ ^ 2 := by
    have h := (energy (flow ω (τ n) u - u)).tsum_eq
    simp only [mode_norm] at h
    exact h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [he, tsum_zero, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using ht.sqrt

/-- In particular, a continuous detector with a nonzero initial reading
cannot decay to zero on any fixed state under the prime flow. -/
theorem no_relaxation (u : Field) (P : Field → ℝ)
    (hc : ContinuousAt P u) (hu : P u ≠ 0) :
    ¬ Tendsto (fun t => P (flow rate t u)) atTop (𝓝 0) := by
  obtain ⟨τ, ht, h⟩ := strong_return rate
  exact fun h0 => hu (tendsto_nhds_unique (hc.tendsto.comp (h u)) (h0.comp ht))

end HilbertSpine.FieldReturn

#print axioms HilbertSpine.FieldReturn.strong_return
#print axioms HilbertSpine.FieldReturn.no_relaxation
