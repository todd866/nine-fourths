import Unification.PrimeTriadFlow
import Unification.HilbertHydrodynamics.ChainTail

/-!
# An autonomous nearest-neighbour trajectory

Write uₙ in coordinates of squared norm ∑ uₙ²/n!. In orthonormal
coordinates the adjacent coefficients are square roots. The trajectory
below solves one fixed system throughout, without changing the active
pair at prescribed times. It exists for positive and negative times.
The result concerns an explicit orbit, not uniqueness on the whole
Hilbert space or a derivation of these coefficients from prime gaps.
-/
noncomputable section
namespace Unification.PrimeTransport.Exchange

open Real Filter Topology

def wave (R t : ℝ) (n : ℕ) := R * exp (-(t^2)/2) * t^n

def packet (R t : ℝ) (n : ℕ) := wave R t n ^ 2 / n.factorial

variable (R t : ℝ)

theorem wave_equation (n : ℕ) :
    HasDerivAt (fun s => wave R s n)
      ((n:ℝ) * wave R t (n-1) - wave R t (n+1)) t := by
  have hd := ((((hasDerivAt_id' t).pow 2).neg.div_const 2).exp.const_mul R).mul
    ((hasDerivAt_id' t).pow n)
  refine hd.congr_deriv ?_
  unfold wave
  simp only [Pi.neg_apply, Pi.pow_apply]
  rw [pow_succ t n]
  ring

theorem wave_reverse (n : ℕ) :
    wave R (-t) n = (-1:ℝ)^n * wave R t n := by
  unfold wave
  rw [neg_sq, show (-t)^n = (-1:ℝ)^n*t^n by rw [← mul_pow, neg_one_mul]]
  ring

theorem packet_formula (n : ℕ) :
    packet R t n = R^2 * exp (-(t^2)) * ((t^2)^n / n.factorial) := by
  unfold packet wave
  rw [mul_pow, mul_pow, sq (exp _), ← exp_add,
    show -(t^2)/2 + -(t^2)/2 = -(t^2) by ring, ← pow_mul, mul_comm n 2, pow_mul]
  ring

theorem wave_overlap (s : ℝ) :
    HasSum (fun n : ℕ => wave R t n * wave R s n / n.factorial)
      (R^2 * exp (-((t-s)^2)/2)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (t*s)).mul_left
    (R^2 * exp (-(t^2)/2) * exp (-(s^2)/2))
  rw [← Real.exp_eq_exp_ℝ, mul_assoc, mul_assoc, ← exp_add, ← exp_add] at h
  convert h using 1
  · funext n
    unfold wave
    rw [mul_pow, exp_add]
    ring
  · congr 2
    ring

theorem packet_total : HasSum (packet R t) (R^2) := by
  change HasSum (fun n => wave R t n ^ 2 / n.factorial) _
  simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div,
    exp_zero, mul_one, ← sq, packet] using wave_overlap R t t

theorem packet_nonneg (n : ℕ) : 0 ≤ packet R t n :=
  div_nonneg (sq_nonneg _) (by positivity)

theorem packet_escape (n : ℕ) :
    Tendsto (fun s => packet R s n) atTop (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => s^2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  have h := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp ht).const_mul
    (R^2)).div_const (n.factorial : ℝ)
  simp only [mul_zero, zero_div] at h
  apply h.congr
  intro s
  rw [packet_formula, Function.comp_apply]
  ring


variable (ω : ℝ) (p : ℕ → Nat.Primes)

def movingAction (n : ℕ) := (logPrice p n - ω)⁻¹ * packet R t n

def remaining := 1 - ∑' n, movingAction R t ω p n

theorem moving_budget (hr : 0 < R^2) (hg : ∀ n, ω + R^2 ≤ logPrice p n) :
    Summable (movingAction R t ω p) ∧ 0 ≤ remaining R t ω p ∧ remaining R t ω p ≤ 1 := by
  have gap (n : ℕ) : R^2 ≤ logPrice p n - ω := by linarith [hg n]
  have lo (n : ℕ) : 0 ≤ movingAction R t ω p n :=
    mul_nonneg (inv_nonneg.mpr (hr.le.trans (gap n))) (packet_nonneg R t n)
  have hi (n : ℕ) : movingAction R t ω p n ≤ (R^2)⁻¹ * packet R t n :=
    mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hr (gap n)) (packet_nonneg R t n)
  have hb := (packet_total R t).mul_left (R^2)⁻¹
  have hs := Summable.of_nonneg_of_le lo hi hb.summable
  have hu := (hs.tsum_le_tsum hi hb.summable).trans_eq hb.tsum_eq
  rw [inv_mul_cancel₀ hr.ne'] at hu
  exact ⟨hs, sub_nonneg.mpr hu, sub_le_self _ (tsum_nonneg lo)⟩

theorem autonomous_ledger (hr : 0 < R^2) (hg : ∀ n, ω + R^2 ≤ logPrice p n) :
    remaining R t ω p + (∑' n, movingAction R t ω p n) = 1 ∧
    HasSum (fun n => logPrice p n * movingAction R t ω p n)
      (ω + R^2 - ω * remaining R t ω p) := by
  refine ⟨sub_add_cancel _ _, ?_⟩
  have hs := (moving_budget R t ω p hr hg).1
  have hb := (packet_total R t).add (hs.hasSum.mul_left ω)
  convert hb using 1
  · funext n
    have hn : 0 < logPrice p n - ω := by linarith [hg n]
    unfold movingAction
    field_simp
    ring
  · unfold remaining
    ring

theorem autonomous_limit (hp : Function.Injective p) (hr : 0 < R^2)
    (hg : ∀ n, ω + R^2 ≤ logPrice p n) :
    Tendsto (fun s => remaining R s ω p) atTop (𝓝 1) ∧
    Tendsto (fun s => ∑' n, logPrice p n * movingAction R s ω p n) atTop (𝓝 (R^2)) := by
  have ht : Tendsto (fun n => logPrice p n - ω) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(price_escape p hp).eventually (eventually_ge_atTop (b+ω))] with n hn
    exact le_sub_iff_add_le.mpr hn
  have hz : Tendsto (fun s => ∑' n, movingAction R s ω p n) atTop (𝓝 0) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro s hs
    exact HilbertSpine.Chain.weighted_escape (f := fun k => packet R (s k))
      (w := fun n => (logPrice p n - ω)⁻¹) (M := R^2)
      (fun k => packet_nonneg R (s k)) (fun k => (packet_total R (s k)).summable)
      (fun k => (packet_total R (s k)).tsum_eq.le) (fun n => (packet_escape R n).comp hs)
      (fun n => inv_nonneg.mpr (by linarith [hg n])) ht.inv_tendsto_atTop
  have hbase : Tendsto (fun s => remaining R s ω p) atTop (𝓝 1) := by
    simpa only [sub_zero, remaining] using (tendsto_const_nhds (x := (1:ℝ))).sub hz
  refine ⟨hbase, ?_⟩
  have h := (tendsto_const_nhds (x := ω + R^2)).sub (hbase.const_mul ω)
  rw [mul_one, add_sub_cancel_left] at h
  exact h.congr fun s => (autonomous_ledger R s ω p hr hg).2.tsum_eq.symm


def current (n : ℕ) := 2 * wave R t n * wave R t (n+1) / n.factorial

theorem current_eq (n : ℕ) : current R t n = 2*t*packet R t n := by
  unfold current packet wave
  rw [pow_succ t n]
  ring

theorem current_reverse (n : ℕ) : current R (-t) n = -current R t n := by
  rw [current_eq, current_eq, packet_formula, packet_formula, neg_sq]
  ring

theorem cell_flux (n : ℕ) :
    HasDerivAt (fun s => packet R s (n+1))
      (current R t n - current R t (n+1)) t := by
  refine (((wave_equation R t (n+1)).pow 2).div_const ((n+1).factorial:ℝ)).congr_deriv ?_
  simp only [current, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Nat.reduceSub, pow_one]
  have h0 : (0:ℝ) < n.factorial := by positivity
  field_simp
  ring

/-- The change in any initial block is exactly the flux at its outer edge. -/
theorem finite_flux (n : ℕ) :
    HasDerivAt (fun s => ∑ k ∈ Finset.range (n+1), packet R s k) (-current R t n) t := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    refine (((wave_equation R t 0).pow 2).div_const ((0:ℕ).factorial:ℝ)).congr_deriv ?_
    simp [current]
  | succ n ih =>
    simp only [Finset.sum_range_succ (n := n+1)]
    exact (ih.add (cell_flux R t n)).congr_deriv (by ring)

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.wave_equation
#print axioms Unification.PrimeTransport.Exchange.wave_reverse
#print axioms Unification.PrimeTransport.Exchange.packet_formula
#print axioms Unification.PrimeTransport.Exchange.wave_overlap
#print axioms Unification.PrimeTransport.Exchange.packet_total
#print axioms Unification.PrimeTransport.Exchange.packet_nonneg
#print axioms Unification.PrimeTransport.Exchange.packet_escape
#print axioms Unification.PrimeTransport.Exchange.moving_budget
#print axioms Unification.PrimeTransport.Exchange.autonomous_ledger
#print axioms Unification.PrimeTransport.Exchange.autonomous_limit
#print axioms Unification.PrimeTransport.Exchange.current_eq
#print axioms Unification.PrimeTransport.Exchange.current_reverse
#print axioms Unification.PrimeTransport.Exchange.cell_flux
#print axioms Unification.PrimeTransport.Exchange.finite_flux
