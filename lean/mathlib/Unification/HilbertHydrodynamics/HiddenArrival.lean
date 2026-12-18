import Unification.HilbertHydrodynamics.ResonantBath

/-!
# Equal-energy arrivals defeat uniform prediction from local histories

Fix a normalized prime clock and any initial cavity amplitude. At arbitrarily
late times a single unit packet can arrive one tick earlier than in a second
preparation. The clocks and the complete cavity histories through the current
time agree. The next cavity populations differ by a fixed positive margin.
The two initial channel states can depend on the horizon.
-/

noncomputable section
namespace HilbertSpine.Scattering
open Observation Unification.Primes
open scoped ComplexConjugate

/-- One of two opposite phases can only increase the signal relative
to blank input by at least the contribution of the incident packet. -/
theorem choose_sign (z x : ℂ) :
    ∃ y : ℂ, ‖y‖ = 1 ∧
      ‖(mix z (x, 0)).1‖ ^ 2 + fraction z ≤ ‖(mix z (x, y)).1‖ ^ 2 := by
  have eq : ‖x + conj z‖ ^ 2 + ‖x - conj z‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  have pick : ∃ y : ℂ, ‖y‖ = 1 ∧ ‖x‖ ^ 2 + ‖z‖ ^ 2 ≤ ‖x - conj z * y‖ ^ 2 := by
    rcases le_total (‖x + conj z‖ ^ 2) (‖x - conj z‖ ^ 2) with h | h
    · exact ⟨1, norm_one, by rw [mul_one]; linarith⟩
    · exact ⟨-1, by simp, by rw [mul_neg_one, sub_neg_eq_add]; linarith⟩
  obtain ⟨y, hy, large⟩ := pick
  refine ⟨y, hy, ?_⟩
  simp only [mix, fraction, mul_zero, sub_zero, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (scale_pos z).le, div_pow, scale_sq, ← add_div]
  exact div_le_div_of_nonneg_right large (by positivity)

def packet (c : Clock) (x : ℂ) (m : ℕ) (y : ℂ) : State :=
  (c, ⟨x, fun k => if k = m then y else 0, fun _ => 0⟩)

theorem packet_energy (r : Nat.Primes) (c : Clock) (x : ℂ) (m : ℕ)
    {y : ℂ} (hy : ‖y‖ = 1) :
    Admissible (packet c x m y).2 ∧
    energy r (packet c x m y) =
      (∑' p, modeEnergy p * ‖c p‖ ^ 2) + modeEnergy r * (‖x‖ ^ 2 + 1) := by
  have one : HasSum (fun k => ‖(packet c x m y).2.incoming k‖ ^ 2) 1 := by
    have point (k : ℕ) : ‖(packet c x m y).2.incoming k‖ ^ 2 =
        if k = m then (1 : ℝ) else 0 := by
      by_cases h : k = m <;> simp [packet, h, hy]
    simp_rw [point]
    exact hasSum_ite_eq m 1
  refine ⟨⟨one.summable, by simp [FiniteStream, packet]⟩, ?_⟩
  rw [energy, mass, one.tsum_eq]
  simp [packet]

theorem cavity_step (r : Nat.Primes) (s : State) (n : ℕ) :
    (future r s (n+1)).2.cavity =
      (mix (read r s.1 n) ((future r s n).2.cavity, s.2.incoming n)).1 := by
  exact (congrArg Prod.fst
    (stream_trace (P := fun k => (future r s k).2) (future_step r s) n)).symm

theorem common_past (r : Nat.Primes) (c : Clock) (x y : ℂ) (n : ℕ) :
    ∀ k ≤ n, (future r (packet c x (n+1) 1) k).2.cavity =
      (future r (packet c x n y) k).2.cavity := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cavity_step, cavity_step, ih (by omega)]
    simp [packet, show k ≠ n + 1 by omega, show k ≠ n by omega]

/-- No length of local history works to arbitrary fixed precision
uniformly over admissible channel preparations of the same energy.
Only the arrival time and the sign of one unit packet need vary. -/
theorem hidden_arrival (r : Nat.Primes) {c : Clock} (hc : HasSum (fun p => ‖c p‖ ^ 2) 2)
    (x : ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ y : ℂ, ‖y‖ = 1 ∧
      (∀ k ≤ n, (future r (packet c x (n+1) 1) k).2.cavity =
        (future r (packet c x n y) k).2.cavity) ∧
      ‖(future r (packet c x (n+1) 1) (n+1)).2.cavity‖ ^ 2 + δ ≤
        ‖(future r (packet c x n y) (n+1)).2.cavity‖ ^ 2 := by
  obtain ⟨b, hb, often⟩ := excitation r hc
  refine ⟨b ^ 2 / (1 + b ^ 2), by positivity, fun N => ?_⟩
  obtain ⟨n, hn, hz⟩ := often N
  have lower : b ^ 2 / (1 + b ^ 2) ≤ fraction (read r c n) := by
    rw [fraction, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ hb.le hz.le 2]
  obtain ⟨y, hy, gain⟩ := choose_sign (read r c n) (future r (packet c x (n+1) 1) n).2.cavity
  refine ⟨n, hn, y, hy, common_past r c x y n, ?_⟩
  rw [cavity_step, cavity_step, ← common_past r c x y n n le_rfl]
  simpa only [packet, Nat.ne_of_lt (Nat.lt_succ_self n), ite_false, ite_true] using
    (add_le_add le_rfl lower).trans gain

end HilbertSpine.Scattering

#print axioms HilbertSpine.Scattering.choose_sign
#print axioms HilbertSpine.Scattering.packet_energy
#print axioms HilbertSpine.Scattering.cavity_step
#print axioms HilbertSpine.Scattering.common_past
#print axioms HilbertSpine.Scattering.hidden_arrival
