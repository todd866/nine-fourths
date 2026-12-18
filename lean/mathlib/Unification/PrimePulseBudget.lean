import Unification.PrimePulseAction

/-!
# Energy of a prime pulse and the inverse stiffness

We sum over ports, so a two-port exchange contributes its Hamiltonian
twice. Fixed ports contribute zero. For summable prepared weights the
energy is finite and constant, even though the reciprocal stiffness
diverges along every channel.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open PrimeOrbitStates ChannelBound Real Filter Topology

variable {d : ℕ} [NeZero d] (σ : ℝ) (f : ℤ → ℤ) (x : CubeRecord d) (t : ℝ)

def edgeEnergy (n : ℕ) : ℝ :=
  let m := partner d f n
  let c := stiffness σ n m
  hamiltonian c (relative (liftPhase x n) (liftPhase x m) t)
    (impulse c (liftPhase x n) (liftPhase x m) t)

/-- A zero stiffness gives zero energy, including at inactive coordinates. -/
theorem edgeEnergy_eq (n : ℕ) :
    edgeEnergy σ f x t n = stiffness σ n (partner d f n) *
      (liftPhase x n - liftPhase x (partner d f n)) ^ 2 / 2 := by
  rcases (stiffness_nonneg σ n (partner d f n)).eq_or_lt with hz | hp
  · simp [edgeEnergy, ← hz, hamiltonian, impulse]
  · exact conserved _ _ _ _ hp

theorem edgeEnergy_fixed (n : ℕ) (hn : partner d f n = n) :
    edgeEnergy σ f x t n = 0 := by
  simp [edgeEnergy_eq, hn]

theorem edgeEnergy_pair (hf : Function.Involutive f) (n : ℕ) :
    edgeEnergy σ f x t (partner d f n) = edgeEnergy σ f x t n := by
  rw [edgeEnergy_eq, edgeEnergy_eq, partner_involutive d hf n,
    stiffness_comm σ (partner d f n) n, sub_sq_comm]

theorem edgeEnergy_bounds (n : ℕ) :
    0 ≤ edgeEnergy σ f x t n ∧ edgeEnergy σ f x t n ≤ weight σ n * π / 8 := by
  rw [edgeEnergy_eq]
  let m := partner d f n
  have hc := stiffness_nonneg σ n m
  have hp := pi_pos
  constructor
  · exact div_nonneg (mul_nonneg hc (sq_nonneg _)) (by norm_num)
  · have hsq := pow_le_pow_left₀ (abs_nonneg _) (lift_sub_le x n m) 2
    rw [sq_abs] at hsq
    calc
      _ ≤ stiffness σ n m * (π / 2) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc) (by norm_num)
      _ = min (weight σ n) (weight σ m) * π / 8 := by
        unfold stiffness
        field_simp
        norm_num
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le) (by norm_num)

theorem edgeEnergy_summable (h : 1 < σ) : Summable (edgeEnergy σ f x t) :=
  Summable.of_nonneg_of_le (fun n => (edgeEnergy_bounds σ f x t n).1)
    (fun n => (edgeEnergy_bounds σ f x t n).2)
    ((((weight_summable_iff σ).mpr h).mul_right π).div_const 8)

/-- The sum over ports is finite, conserved and bounded by the prepared mass times π/8. -/
theorem total_energy (h : 1 < σ) :
    Summable (edgeEnergy σ f x t) ∧
    (∑' n, edgeEnergy σ f x t n) = ∑' n, edgeEnergy σ f x 0 n ∧
    (∑' n, edgeEnergy σ f x t n) ≤ (∑' n, weight σ n) * π / 8 := by
  have hs := edgeEnergy_summable σ f x t h
  have hu := ((((weight_summable_iff σ).mpr h).hasSum).mul_right π).div_const 8
  refine ⟨hs, tsum_congr (fun n => ?_), ?_⟩
  · rw [edgeEnergy_eq, edgeEnergy_eq]
  · exact (hs.tsum_le_tsum (fun n => (edgeEnergy_bounds σ f x t n).2) hu.summable).trans_eq
      hu.tsum_eq

/-- The choice of partner cannot prevent stiffness from tending to zero. -/
theorem stiffness_decay (i : Fin d) (h : 1 < σ) :
    Tendsto (fun j : ℤ => stiffness σ (slots d (j,i)).val (slots d (f j,i)).val)
      atTop (𝓝 0) := by
  have hinj : Function.Injective (fun j : ℤ => (slots d (j,i)).val) := by
    intro j k he
    exact congrArg Prod.fst ((slots d).injective (Subtype.ext he))
  have hw := ((weight_summable_iff σ).mpr h).comp_injective hinj
  have hlim : Tendsto (fun j : ℤ => weight σ (slots d (j,i)).val / π) atTop (𝓝 0) := by
    simpa only [zero_div, Function.comp_apply] using (hw.tendsto_cofinite_zero.mono_left atTop_le_cofinite).div_const π
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j => stiffness_nonneg σ _ _) ?_
  exact Eventually.of_forall fun j => div_le_div_of_nonneg_right (min_le_left _ _) pi_pos.le

/-- Every slot has positive stiffness, yet its inverse exceeds any fixed bound eventually. -/
theorem inverse_stiffness_escape (i : Fin d) (h : 1 < σ) :
    Tendsto (fun j : ℤ => (stiffness σ (slots d (j,i)).val (slots d (f j,i)).val)⁻¹)
      atTop atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨stiffness_decay σ f i h,
    Eventually.of_forall fun j => stiffness_pos σ j (f j) i⟩

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.edgeEnergy_eq
#print axioms Unification.PrimeTransport.Exchange.edgeEnergy_fixed
#print axioms Unification.PrimeTransport.Exchange.edgeEnergy_pair
#print axioms Unification.PrimeTransport.Exchange.edgeEnergy_bounds
#print axioms Unification.PrimeTransport.Exchange.edgeEnergy_summable
#print axioms Unification.PrimeTransport.Exchange.total_energy
#print axioms Unification.PrimeTransport.Exchange.stiffness_decay
#print axioms Unification.PrimeTransport.Exchange.inverse_stiffness_escape
