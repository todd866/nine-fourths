import Unification.HilbertHydrodynamics.ResonantGate

/-!
# Local energy escapes along a reversible channel

A deterministic sequence of complex couplings can be arbitrarily weak
for long stretches. Infinitely many crossings of one positive threshold
suffice. The incoming amplitudes may be any square-summable sequence.
-/

noncomputable section
namespace HilbertSpine.Scattering
open Filter Topology

/-- The visible, incoming and outgoing amplitudes at the nth collision. -/
def Trace (z x y q : ℕ → ℂ) : Prop :=
  ∀ n, mix (z n) (x n, y n) = (x (n+1), q n)

theorem ledger {z x y q : ℕ → ℂ} (h : Trace z x y q) (n : ℕ) :
    ‖x n‖ ^ 2 + ∑ i ∈ Finset.range n, ‖q i‖ ^ 2 =
      ‖x 0‖ ^ 2 + ∑ i ∈ Finset.range n, ‖y i‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb := balance (z n) (x n, y n)
    rw [h n] at hb
    dsimp only at hb
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- If the coupling is appreciable, some amplitude must be visible
in the arriving or departing stream. -/
theorem port_bound {z x y q : ℂ} (hq : (mix z (x, y)).2 = q)
    {b : ℝ} (hb : 0 < b) (hz : b < ‖z‖) :
    b ^ 2 * ‖x‖ ^ 2 ≤ 2 * (1 + b ^ 2) * (‖q‖ ^ 2 + ‖y‖ ^ 2) := by
  have eq : z * x = q * (scale z : ℂ) - y := by
    rw [← hq]
    simp only [mix, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (scale_pos z).ne'),
      add_sub_cancel_right]
  have tri := norm_sub_le (q * (scale z : ℂ)) y
  rw [← eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (scale_pos z).le] at tri
  have hsq : (‖z‖ * ‖x‖) ^ 2 ≤ (‖q‖ * scale z + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) tri 2
  have major : ‖z‖ ^ 2 * ‖x‖ ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) * (‖q‖ ^ 2 + ‖y‖ ^ 2) := by
    have hs := congrArg (fun a : ℝ => ‖q‖ ^ 2 * a) (scale_sq z)
    nlinarith only [hs, hsq, sq_nonneg (‖q‖ * scale z - ‖y‖), sq_nonneg (‖z‖ * ‖y‖)]
  have bz := pow_le_pow_left₀ hb.le hz.le 2
  apply (mul_le_mul_iff_right₀ (show 0 < ‖z‖ ^ 2 from by have := hb.trans hz; positivity)).mp
  nlinarith only [mul_le_mul_of_nonneg_left major (sq_nonneg b),
    mul_le_mul_of_nonneg_right bz (show 0 ≤ ‖q‖ ^ 2 + ‖y‖ ^ 2 by positivity)]

/-- The entire initial population plus the finite incoming population
eventually leaves by the outgoing port. No randomness or reset is used. -/
theorem escape {z x y q : ℕ → ℂ} (h : Trace z x y q)
    (hy : Summable (fun n => ‖y n‖ ^ 2))
    (drive : ∃ b : ℝ, 0 < b ∧ ∀ N : ℕ, ∃ n ≥ N, b < ‖z n‖) :
    Tendsto (fun n => ‖x n‖ ^ 2) atTop (𝓝 0) ∧
    HasSum (fun n => ‖q n‖ ^ 2) (‖x 0‖ ^ 2 + ∑' n, ‖y n‖ ^ 2) := by
  have hq : Summable (fun n => ‖q n‖ ^ 2) := by
    apply summable_of_sum_range_le (c := ‖x 0‖ ^ 2 + ∑' n, ‖y n‖ ^ 2) (fun _ => sq_nonneg _)
    intro n
    have bound := hy.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _)
    linarith [ledger h n, sq_nonneg ‖x n‖]
  let m := ‖x 0‖ ^ 2 + (∑' n, ‖y n‖ ^ 2) - ∑' n, ‖q n‖ ^ 2
  have lim : Tendsto (fun n => ‖x n‖ ^ 2) atTop (𝓝 m) := by
    refine ((hy.hasSum.tendsto_sum_nat.const_add (‖x 0‖ ^ 2)).sub
      hq.hasSum.tendsto_sum_nat).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    linarith [ledger h n]
  obtain ⟨b, hb, often⟩ := drive
  have zero : m = 0 := by
    have upper := le_of_tendsto_of_tendsto_of_frequently (lim.const_mul (b ^ 2))
      ((hq.tendsto_atTop_zero.add hy.tendsto_atTop_zero).const_mul (2 * (1 + b ^ 2)))
      (frequently_atTop.mpr (fun N => by
        obtain ⟨n, hn, hz⟩ := often N
        exact ⟨n, hn, port_bound (congrArg Prod.snd (h n)) hb hz⟩))
    have lower : 0 ≤ m := ge_of_tendsto lim (Eventually.of_forall fun n => sq_nonneg _)
    simp only [add_zero, mul_zero] at upper
    exact le_antisymm (nonpos_of_mul_nonpos_right upper (by positivity)) lower
  rw [zero] at lim
  exact ⟨lim, (sub_eq_zero.mp zero).symm ▸ hq.hasSum⟩

theorem no_inflow {z x y q : ℕ → ℂ} (h : Trace z x y q) (hy : ∀ n, y n = 0) :
    Antitone (fun n => ‖x n‖ ^ 2) := by
  apply antitone_nat_of_succ_le
  intro n
  have hb := balance (z n) (x n, y n)
  rw [h n, hy n] at hb
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hb
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq hb

end HilbertSpine.Scattering

#print axioms HilbertSpine.Scattering.ledger
#print axioms HilbertSpine.Scattering.port_bound
#print axioms HilbertSpine.Scattering.escape
#print axioms HilbertSpine.Scattering.no_inflow
