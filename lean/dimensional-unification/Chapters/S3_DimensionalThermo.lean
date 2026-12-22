import Chapters.S2_SecondFoldPrimes

/-!
# Chapter 3: Dimensionality Thermodynamics

Connecting dimensional expansion and collapse directly to Landauer's heat bound:

1. **Landauer erasure floor (`landauer_m_bit_erasure`):** collapsing an `m`-bit uniform state to
   a point mass pays at least `m · k_B T ln 2`.
2. **Reversible expansion is erasure-free (`reversible_bijection_zero_entropy_change`):**
   transporting a state along any bijection `U : Ω ≃ Ω` preserves Shannon entropy identically
   (`ΔH = 0`, zero minimum Landauer cost).
3. **Thermodynamic incentive for expansion + minimal collapse
   (`thermodynamic_incentive_for_reversible_expansion`):** for `b < m`, collapsing only a `b`-bit
   anchor and carrying the remaining `m - b` bits reversibly saves strictly positive Landauer heat
   `(m - b) · k_B T ln 2 > 0`.
4. **Anchor-reset upkeep rate (`anchor_upkeep_rate_per_tick_ge`):** a pattern circling on a
   reversible bijection loses zero distinctions, while resetting its `b`-bit anchor `R > 0` times
   requires average heat dissipation `≥ b · k_B T ln 2` per tick.

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S3

open DimensionalUnification.S0 DimensionalUnification.S2
open scoped BigOperators

/-- **Landauer's `m`-bit erasure floor:** resetting an `m`-bit uniform state to a point mass
dissipates at least `m · k_B T ln 2` heat. -/
theorem landauer_m_bit_erasure {bath : ThermalBath} (m : ℕ)
    (target : Fin m → Bool)
    (proc : ThermodynamicProcess (Fin m → Bool) bath)
    (hinit : proc.initial = uniformBits m)
    (hfinal : proc.final = ProbDist.pointMass target) :
    (m : ℝ) * (bath.kT * Real.log 2) ≤ proc.heat := by
  have hlaw := proc.second_law
  rw [hinit, hfinal, uniformBits_entropy, shannonEntropy_pointMass, sub_zero] at hlaw
  linarith

/-- **Thermodynamic incentive for dimensional expansion + minimal collapse:**
for any `b < m` and positive bath temperature `0 < bath.kT`:
- collapsing all `m` bits pays at least `m k_B T ln 2`;
- collapsing only a `b`-bit anchor has a strictly lower floor `b k_B T ln 2`, leaving exact
  positive savings `(m - b) k_B T ln 2 > 0` for reversible expansion. -/
theorem thermodynamic_incentive_for_reversible_expansion
    {bath : ThermalBath} {b m : ℕ} (hbm : b < m)
    (targetFull : Fin m → Bool)
    (fullProc : ThermodynamicProcess (Fin m → Bool) bath)
    (hinit : fullProc.initial = uniformBits m)
    (hfinal : fullProc.final = ProbDist.pointMass targetFull) :
    (m : ℝ) * (bath.kT * Real.log 2) ≤ fullProc.heat ∧
    (b : ℝ) * (bath.kT * Real.log 2) < (m : ℝ) * (bath.kT * Real.log 2) ∧
    0 < ((m - b : ℕ) : ℝ) * (bath.kT * Real.log 2) ∧
    (b : ℝ) * (bath.kT * Real.log 2) + ((m - b : ℕ) : ℝ) * (bath.kT * Real.log 2) =
      (m : ℝ) * (bath.kT * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hunit : 0 < bath.kT * Real.log 2 := mul_pos bath.hkT hlog2
  have hfull := landauer_m_bit_erasure m targetFull fullProc hinit hfinal
  have hdiff_pos : 0 < ((m - b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hbm)
  have hsum : (b : ℝ) * (bath.kT * Real.log 2) + ((m - b : ℕ) : ℝ) * (bath.kT * Real.log 2) =
      (m : ℝ) * (bath.kT * Real.log 2) := by
    have hcast : ((b : ℝ) + ((m - b : ℕ) : ℝ)) = (m : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hbm.le
    calc
      (b : ℝ) * (bath.kT * Real.log 2) + ((m - b : ℕ) : ℝ) * (bath.kT * Real.log 2)
          = ((b : ℝ) + ((m - b : ℕ) : ℝ)) * (bath.kT * Real.log 2) := by ring
      _ = (m : ℝ) * (bath.kT * Real.log 2) := by rw [hcast]
  have hstrict : (b : ℝ) * (bath.kT * Real.log 2) < (m : ℝ) * (bath.kT * Real.log 2) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hbm) hunit
  exact ⟨hfull, hstrict, mul_pos hdiff_pos hunit, hsum⟩

/-- **Anchor-reset upkeep rate:** circling on a reversible bijection `U : W ≃ W` loses zero
distinctions, while resetting a `b`-bit anchor `R > 0` times from uniform priors requires an
average heat dissipation of at least `b k_B T ln 2` per tick. -/
theorem anchor_upkeep_rate_per_tick_ge {W : Type*} (U : W ≃ W)
    {bath : ThermalBath} (b R : ℕ) (hR : 0 < R)
    (target : Fin R → (Fin b → Bool))
    (procs : Fin R → ThermodynamicProcess (Fin b → Bool) bath)
    (hinit : ∀ r, (procs r).initial = uniformBits b)
    (hfinal : ∀ r, (procs r).final = ProbDist.pointMass (target r)) :
    Function.Injective U ∧
    (b : ℝ) * (bath.kT * Real.log 2) ≤ (∑ r : Fin R, (procs r).heat) / (R : ℝ) := by
  refine ⟨U.injective, ?_⟩
  have hsum : (R : ℝ) * ((b : ℝ) * (bath.kT * Real.log 2)) ≤ ∑ r : Fin R, (procs r).heat := by
    calc
      (R : ℝ) * ((b : ℝ) * (bath.kT * Real.log 2))
          = ∑ _r : Fin R, ((b : ℝ) * (bath.kT * Real.log 2)) := by simp
      _ ≤ ∑ r : Fin R, (procs r).heat :=
        Finset.sum_le_sum fun r _ =>
          landauer_m_bit_erasure b (target r) (procs r) (hinit r) (hfinal r)
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  exact (le_div_iff₀ hRpos).mpr (by simpa [mul_comm] using hsum)

/-- Cross-space thermodynamic compression process from `Ω₁` to `Ω₂` obeying the second law
`k_B T (H(initial) - H(final)) ≤ heat`. -/
structure CrossSpaceProcess (Ω₁ Ω₂ : Type*) [Fintype Ω₁] [Fintype Ω₂] (bath : ThermalBath) where
  initial : ProbDist Ω₁
  final : ProbDist Ω₂
  heat : ℝ
  second_law : bath.kT * (shannonEntropy initial - shannonEntropy final) ≤ heat

/-- **Dimensional compression heat floor:** squeezing an `m`-bit uniform state into any
`k`-bit state space (`k ≤ m`) dissipates at least `(m - k) · k_B T ln 2` heat. -/
theorem dimensional_compression_heat_floor {bath : ThermalBath} {k m : ℕ} (hkm : k ≤ m)
    (proc : CrossSpaceProcess (Fin m → Bool) (Fin k → Bool) bath)
    (hinit : proc.initial = uniformBits m) :
    ((m - k : ℕ) : ℝ) * (bath.kT * Real.log 2) ≤ proc.heat := by
  have hlaw := proc.second_law
  rw [hinit, uniformBits_entropy] at hlaw
  have hmax : shannonEntropy proc.final ≤ shannonEntropy (uniformBits k) :=
    uniform_max_entropy proc.final
  rw [uniformBits_entropy] at hmax
  have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm
  have hsub : (m : ℝ) * Real.log 2 - (k : ℝ) * Real.log 2 ≤
      (m : ℝ) * Real.log 2 - shannonEntropy proc.final := by linarith
  have hmul : bath.kT * ((m : ℝ) * Real.log 2 - (k : ℝ) * Real.log 2) ≤
      bath.kT * ((m : ℝ) * Real.log 2 - shannonEntropy proc.final) :=
    mul_le_mul_of_nonneg_left hsub bath.hkT.le
  rw [hcast]
  linarith

/-- Mandatory Landauer erasure floor `(m - k)_+ · k_B T ln 2` when routing an `m`-bit
transition through a `k`-bit bridge (`0` once `k ≥ m`). -/
noncomputable def bridgeErasureFloor (bath : ThermalBath) (m k : ℕ) : ℝ :=
  ((m - k : ℕ) : ℝ) * (bath.kT * Real.log 2)

/-- Combined Landauer erasure plus mediator upkeep floor for a `k`-bit translator with per-bit
upkeep fraction `α` (`0 < α < 1`). -/
noncomputable def totalBridgeFloor (bath : ThermalBath) (m : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  bridgeErasureFloor bath m k + α * (k : ℝ) * (bath.kT * Real.log 2)

/-- **Goldilocks finite higher-dimensional translator theorem:**
for an `m`-bit cross-domain transition above a `b`-bit low-dimensional crust (`b < m`) with
any mediator upkeep fraction `0 < α < 1`:
1. Any crust-level bridge (`k ≤ b`) pays strictly positive mandatory Landauer erasure heat and
   strictly exceeds the `k = m` total heat floor;
2. A **finite** higher-dimensional bridge (`k = m`, `b < m`, `Finite (Fin m → Bool)`) achieves
   zero mandatory erasure (`bridgeErasureFloor = 0`) and is the **unique global minimum** of
   `totalBridgeFloor` over all `k : ℕ`;
3. Any excess dimension `k > m` buys zero additional erasure savings while strictly raising
   heat cost;
4. Active mediator cost is unbounded as `k → ∞` (no infinite-dimensional translator is needed
   or thermodynamically optimal for a bounded transition). -/
theorem goldilocks_translator_dimension
    {bath : ThermalBath} {b m : ℕ} {α : ℝ}
    (hbm : b < m) (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ k : ℕ, k ≤ b →
      0 < bridgeErasureFloor bath m k ∧
      totalBridgeFloor bath m α m < totalBridgeFloor bath m α k) ∧
    (b < m ∧ Finite (Fin m → Bool) ∧ bridgeErasureFloor bath m m = 0 ∧
      ∀ k : ℕ, k ≠ m → totalBridgeFloor bath m α m < totalBridgeFloor bath m α k) ∧
    (∀ k : ℕ, m < k →
      bridgeErasureFloor bath m k = 0 ∧
      totalBridgeFloor bath m α m < totalBridgeFloor bath m α k) ∧
    (∀ E_max : ℝ, ∃ k : ℕ, E_max < totalBridgeFloor bath m α k) := by
  have hu : 0 < bath.kT * Real.log 2 := mul_pos bath.hkT (Real.log_pos (by norm_num))
  have hmin : ∀ k : ℕ, k ≠ m → totalBridgeFloor bath m α m < totalBridgeFloor bath m α k := by
    intro k hne
    unfold totalBridgeFloor bridgeErasureFloor
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
    rcases lt_or_gt_of_ne hne with hkm | hmk
    · have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm.le
      have hlt : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
      rw [hcast]
      have hdiff : 0 < (1 - α) * ((m : ℝ) - (k : ℝ)) * (bath.kT * Real.log 2) :=
        mul_pos (mul_pos (by linarith) (by linarith)) hu
      linarith
    · have hzero : m - k = 0 := Nat.sub_eq_zero_of_le hmk.le
      have hlt : (m : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hmk
      rw [hzero]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hα0) hu
  refine ⟨?_, ⟨hbm, inferInstance, by simp [bridgeErasureFloor], hmin⟩, ?_, ?_⟩
  · intro k hkb
    have hkm : k < m := lt_of_le_of_lt hkb hbm
    have hpos : 0 < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkm)
    exact ⟨mul_pos hpos hu, hmin k (Nat.ne_of_lt hkm)⟩
  · intro k hmk
    have hzero : m - k = 0 := Nat.sub_eq_zero_of_le hmk.le
    exact ⟨by simp [bridgeErasureFloor, hzero], hmin k (Nat.ne_of_gt hmk)⟩
  · intro E_max
    have hαu : 0 < α * (bath.kT * Real.log 2) := mul_pos hα0 hu
    obtain ⟨k, hk⟩ := exists_nat_gt (E_max / (α * (bath.kT * Real.log 2)))
    refine ⟨k, ?_⟩
    have hmul : E_max < (k : ℝ) * (α * (bath.kT * Real.log 2)) :=
      (div_lt_iff₀ hαu).mp hk
    have hnn : 0 ≤ bridgeErasureFloor bath m k := by
      unfold bridgeErasureFloor
      exact mul_nonneg (Nat.cast_nonneg _) hu.le
    unfold totalBridgeFloor
    linarith

end DimensionalUnification.S3
