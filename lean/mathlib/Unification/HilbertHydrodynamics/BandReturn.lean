import Unification.HilbertHydrodynamics.BandCollision

/-!
# Free returns at fixed bandwidth

Every fixed frame admits a sequence of arbitrarily late, simultaneous
phase returns. This concerns free propagation of a pulse at the port.
The coupling may change later pulses, and the return times may depend
on the frame.
-/

noncomputable section
namespace HilbertSpine.Band
open Filter Topology Metric

theorem phase_returns (B : Frame) :
    ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧
      ∀ j, Tendsto (fun n => B.phase j ^ L n) atTop (𝓝 1) := by
  let w : ℕ → Circle := fun j => ⟨B.phase j, mem_sphere_zero_iff_norm.mpr (B.unit j)⟩
  let x : ℕ → (ℕ → Circle) := fun k j => w j ^ k
  obtain ⟨z, φ, hφ, lim⟩ := CompactSpace.tendsto_subseq x
  let L := fun n => φ (φ n + n) - φ n
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono (f := id) ?_ tendsto_id
    intro n
    exact Nat.le_sub_of_add_le (by rw [add_comm]; exact hφ.id_le (φ n + n))
  refine ⟨L, hL, ?_⟩
  intro j
  have arg : Tendsto (fun n => φ n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (φ n)) tendsto_id
  have b : Tendsto (fun n => x (φ n) j) atTop (𝓝 (z j)) := tendsto_pi_nhds.mp lim j
  have a : Tendsto (fun n => x (φ (φ n + n)) j) atTop (𝓝 (z j)) := b.comp arg
  have q : Tendsto (fun n => x (φ (φ n + n)) j / x (φ n) j) atTop (𝓝 1) := by
    simpa using a.div' b
  have u : Tendsto (fun n => x (L n) j) atTop (𝓝 1) := by
    refine q.congr' (Eventually.of_forall fun n => ?_)
    have le : φ n ≤ φ (φ n + n) := (Nat.le_add_right _ _).trans (hφ.id_le _)
    dsimp only [x, L]
    rw [pow_sub _ le, div_eq_mul_inv]
  have hc : Continuous (fun y : Circle => (y : ℂ)) := continuous_subtype_val
  exact (hc.tendsto 1).comp u

theorem free_return (B : Frame) {ε : ℝ} (hε : 0 < ε) (start : ℕ) :
    ∃ k : ℕ, start ≤ k ∧ ‖moment B (k : ℤ) - 1‖ < ε := by
  obtain ⟨L, hL, phases⟩ := phase_returns B
  have one : ∑ j ∈ B.sites, (B.μ j : ℂ) = 1 := by exact_mod_cast B.total
  have h : Tendsto (fun n => moment B (L n : ℤ)) atTop (𝓝 (∑ j ∈ B.sites, (B.μ j : ℂ))) := by
    simp only [moment, mean, zpow_natCast]
    refine tendsto_finsetSum _ fun j _ => ?_
    simpa only [mul_one] using (phases j).const_mul (B.μ j : ℂ)
  rw [one] at h
  have close : Tendsto (fun n => ‖moment B (L n : ℤ) - 1‖) atTop (𝓝 0) := by
    simpa using (h.sub_const 1).norm
  obtain ⟨n, hn, near⟩ := ((hL.eventually_ge_atTop start).and (close.eventually_lt_const hε)).exists
  exact ⟨L n, hn, near⟩

end HilbertSpine.Band

#print axioms HilbertSpine.Band.phase_returns
#print axioms HilbertSpine.Band.free_return
