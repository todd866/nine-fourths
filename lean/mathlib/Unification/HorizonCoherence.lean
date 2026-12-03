import Unification.Coherence
import Unification.PageCurve

/-!
# Coherence capacity at a horizon

This is a toy-model correspondence. The Page envelope is the Rényi-2 bound of
`PageCurve`'s finite unitary model. To compare it with coherence, we also count one
independent binary input per emission step and ask whether all input histories can
be written into the remaining interior alone. The thermal bound applies to a
separate encoding process coupled to the Hawking bath. Nothing here resolves the
black-hole information problem.
-/

namespace Unification.HorizonCoherence

open Coherence PageCurve

section Absorption

variable {A C : Type*} [Fintype A] {N steps : ℕ} {P : TolerancePartition A C} {c : C}
  {initial : QubitReg N} {step : A × QubitReg N → A × QubitReg N}

/-- A finite interior with `N` bits has `2^N` basis states. Returning the shadow
to its representative while retaining all histories in the interior limits the
number of absorptions to `N / log₂ k` for a perturbation class of size `k > 1`. -/
theorem horizon_as_interior
    (coheres : ∀ n < steps, IsCoheringOn P step
      (usedStates P c (Set.range (historyInterior step P c initial n))))
    (nontrivial : 1 < Fintype.card (ToleranceClass P c)) :
    (steps : ℝ) ≤ (N : ℝ) / Real.logb 2 (Fintype.card (ToleranceClass P c) : ℝ) := by
  have h := coherence_steps_le_log coheres nontrivial
  rw [card_qubitReg, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, ← Real.inv_logb] at h
  simpa only [div_eq_mul_inv] using h

/-- One binary input per absorption gives at most `N` absorptions. The
Bekenstein–Hawking capacity hypothesis bounds this count by the entropy in bits,
as in `PageCurve.BekensteinBoundedSchedule.qubit_cap`. -/
theorem horizon_qubit_absorptions_le
    (coheres : ∀ n < steps, IsCoheringOn P step
      (usedStates P c (Set.range (historyInterior step P c initial n))))
    (binary : Fintype.card (ToleranceClass P c) = 2)
    {pc : BlackHole.PhysicalConstants} {M : ℝ} (capacity : (N : ℝ) ≤ BlackHole.bhBits pc M) :
    steps ≤ N ∧ (steps : ℝ) ≤ BlackHole.bhBits pc M := by
  have h := horizon_as_interior coheres (by rw [binary]; decide)
  rw [binary, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, div_one] at h
  exact ⟨Nat.cast_le.mp h, h.trans capacity⟩

end Absorption

/-- Strict interior overflow occurs exactly on the strictly interior-limited
branch of the Page envelope. The history space at step `k` counts all `k`
independent binary inputs in the toy comparison. -/
theorem overflow_at_page_time {N : ℕ} (k : Fin (N + 1)) :
    (Fintype.card (QubitReg (N - k.val)) < Fintype.card (QubitReg k.val) ↔ N / 2 < k.val) ∧
    pageCurveUpperBound N k.val =
      if k.val ≤ N / 2 then hawkingThermalCurve k.val else hawkingThermalCurve (N - k.val) := by
  have hk : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
  constructor
  · rw [card_qubitReg, card_qubitReg, pow_lt_pow_iff_right₀ (show (1 : ℕ) < 2 by decide)]
    omega
  · unfold pageCurveUpperBound hawkingThermalCurve
    split
    · rw [min_eq_left (by omega : k.val ≤ N - k.val)]
    · rw [min_eq_right (by omega : N - k.val ≤ k.val)]

/-- For a nonempty initial register, the first strict overflow is one emission
after the floor-midpoint Page time. For even `N`, the branches tie at the
midpoint. For odd `N`, the two middle steps have the same envelope height. -/
theorem first_overflow_step {N : ℕ} (hN : 0 < N) :
    IsLeast {k : ℕ | k ≤ N ∧ Fintype.card (QubitReg (N - k)) < Fintype.card (QubitReg k)}
      (N / 2 + 1) := by
  have hfirst : N / 2 + 1 ≤ N := by omega
  have hfirstOverflow := (overflow_at_page_time
    ⟨N / 2 + 1, Nat.lt_succ_of_le hfirst⟩).1.mpr (Nat.lt_succ_self (N / 2))
  refine ⟨⟨hfirst, hfirstOverflow⟩, ?_⟩
  rintro k ⟨hk, hoverflow⟩
  exact Nat.succ_le_of_lt ((overflow_at_page_time ⟨k, Nat.lt_succ_of_le hk⟩).1.mp hoverflow)

/-- If the joint record preserves every history, the exterior register must
provide at least the bit deficit of the interior. -/
theorem overflow_requires_exterior_bits {N exterior : ℕ} (k : Fin (N + 1))
    {encode : QubitReg k.val → QubitReg (N - k.val) × QubitReg exterior}
    (preserves : Function.Injective encode) :
    k.val - (N - k.val) ≤ exterior := by
  have h := Fintype.card_le_of_injective encode preserves
  rw [Fintype.card_prod, card_qubitReg, card_qubitReg, card_qubitReg, ← pow_add,
    pow_le_pow_iff_right₀ (show (1 : ℕ) < 2 by decide)] at h
  omega

/-- Past the floor-midpoint, a fixed-shadow encoding into the remaining interior
must merge histories. If the history is reset with only this interior record
retained, at least `k - (N - k)` bits are lost from uniform histories. The
Landauer heat per bit of that deficit is bounded below by the Hawking energy
derivative. Retaining distinctions in radiation is compatible with unitary
evolution and falls outside this interior-only thermal process. -/
theorem overflow_heat_hawking {pc : BlackHole.PhysicalConstants} {M : ℝ} (hM : 0 < M)
    {N : ℕ} (k : Fin (N + 1)) (pastPage : N / 2 < k.val)
    {encode : QubitReg k.val → QubitReg (N - k.val)}
    (run : EncodingProcess (BlackHole.hawkingBath pc M hM) encode) :
    ¬ Function.Injective encode ∧
    pc.kB * BlackHole.hawkingTemp pc M * Real.log 2 *
      ((k.val : ℝ) - ((N - k.val : ℕ) : ℝ)) ≤ run.process.heat ∧
    HasDerivAt (BlackHole.energyOfBits pc)
      (pc.kB * BlackHole.hawkingTemp pc M * Real.log 2) (BlackHole.bhBits pc M) := by
  have hoverflow := (overflow_at_page_time k).1.mpr pastPage
  have hstates : Fintype.card (QubitReg (N - k.val)) < Fintype.card Bool ^ k.val := by
    simpa only [card_qubitReg, Fintype.card_bool] using hoverflow
  have hmerge := (coherence_overflow (K := Bool) (T := k.val) (result := fun h => ((), encode h))
    (fun _ => rfl) hstates).1
  have hheat := (coherence_overflow_heat run hstates).2
  refine ⟨fun hinj => hmerge (fun _ _ h => hinj (congrArg Prod.snd h)), ?_, ?_⟩
  · simpa only [Fintype.card_bool, card_qubitReg, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, BlackHole.hawkingBath_kT] using hheat
  · simpa only [BlackHole.hawkingBath_kT] using (BlackHole.evaporation_at_landauer_bound pc hM).2.1

/-- A horizon patch with positive constant heat flux and temperature over the
registration interval. `heat_balance` is Jacobson's Clausius relation expressed
in rates. `entropyRate` is measured in thermodynamic entropy per unit time. -/
structure HorizonPatch (bath : Landauer.ThermalBath) where
  heatFlux : ℝ
  heatFlux_pos : 0 < heatFlux
  entropyRate : ℝ
  heat_balance : heatFlux = bath.T * entropyRate
  writeBandwidth : ℝ
  writeBandwidth_eq : writeBandwidth = heatFlux / (bath.kT * Real.log 2)

/-- The rate of entropy change in bits equals the heat-limited write bandwidth
under the heat-balance hypothesis. -/
theorem HorizonPatch.entropy_bit_rate {bath : Landauer.ThermalBath} (patch : HorizonPatch bath) :
    patch.entropyRate / (bath.k * Real.log 2) = patch.writeBandwidth := by
  rw [patch.writeBandwidth_eq, patch.heat_balance, Landauer.ThermalBath.kT]
  field_simp [bath.hk.ne', bath.hT.ne', (Real.log_pos one_lt_two).ne']

/-- If registering `r` bits requires that much entropy change at this rate,
every elapsed registration time is at least `r / writeBandwidth`. -/
theorem HorizonPatch.registration_time_ge {bath : Landauer.ThermalBath} (patch : HorizonPatch bath)
    {r elapsed : ℝ} (registers : r ≤ elapsed * (patch.entropyRate / (bath.k * Real.log 2))) :
    r / patch.writeBandwidth ≤ elapsed := by
  have hpos : 0 < patch.writeBandwidth := by
    rw [patch.writeBandwidth_eq]
    exact div_pos patch.heatFlux_pos (mul_pos bath.kT_pos (Real.log_pos one_lt_two))
  rw [patch.entropy_bit_rate] at registers
  exact (div_le_iff₀ hpos).2 registers

/-- With one bit per operation and a normalized whole-record requirement of
`n^(9/4)` operations, the same conditional time bound applies.
`Registration.WholeProductScaling` uses this exponent with a general leading
coefficient and a threshold. -/
theorem HorizonPatch.whole_registration_time_ge {bath : Landauer.ThermalBath}
    (patch : HorizonPatch bath) (n : ℕ) {elapsed : ℝ}
    (registers : (n : ℝ) ^ ((9 : ℝ) / 4) ≤
      elapsed * (patch.entropyRate / (bath.k * Real.log 2))) :
    (n : ℝ) ^ ((9 : ℝ) / 4) / patch.writeBandwidth ≤ elapsed :=
  patch.registration_time_ge registers

end Unification.HorizonCoherence

#print axioms Unification.HorizonCoherence.horizon_as_interior
#print axioms Unification.HorizonCoherence.horizon_qubit_absorptions_le
#print axioms Unification.HorizonCoherence.overflow_at_page_time
#print axioms Unification.HorizonCoherence.first_overflow_step
#print axioms Unification.HorizonCoherence.overflow_requires_exterior_bits
#print axioms Unification.HorizonCoherence.overflow_heat_hawking
#print axioms Unification.HorizonCoherence.HorizonPatch.entropy_bit_rate
#print axioms Unification.HorizonCoherence.HorizonPatch.registration_time_ge
#print axioms Unification.HorizonCoherence.HorizonPatch.whole_registration_time_ge
