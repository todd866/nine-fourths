import Unification.PhysicalMatMulFloor

/-!
# Rate–dimension trade-off, representable width, and configuration alignment counts

This module establishes the quantitative trade-off between commit rate and represented dimension
under a fixed power budget, together with the time-free configuration count of multi-phase
alignment and its quadratic minimum lock population.

## What is proved
1. **Budget (`powerFloor`, `recorded_commit_power_floor`, `persistent_multiTick_power_floor`,
   `powerFloor_strictMono_rate`, `powerFloor_strictMonoOn_dim`):**
   Combining the recorded smooth matrix-multiplication heat floor
   (`Unification.PhysicalMatMulFloor.recorded_smooth_matmul_heat_floor` and
   `Unification.PhysicalMatMulFloor.persistent_multiTick_matmul_per_tick_floor`, with the matrix
   rank lower bound kept as an explicit hypothesis) with `D = n²` yields the per-commit heat floor
   `commitHeatFloor bath D = (1/2) * (k_B T ln 2) * D^(9/8)` and power floor
   `powerFloor bath f D = f * (1/2) * (k_B T ln 2) * D^(9/8)`. `powerFloor bath f D` is strictly
   increasing in `f` (for `D > 0`) and strictly increasing in `D ≥ 0` (for `f > 0`).
2. **Iso-power curve (`maxRate`, `powerFloor_le_iff_le_maxRate`, `maxRate_strictAntiOn_dim`,
   `coordThroughput_eq`, `coordThroughput_strictAntiOn`, `coordPerHeat_strictAntiOn`,
   `serialCoordPerHeat_eq_const`, `isoPower_throughput_vs_serial`):**
   At fixed power `P`, the largest admissible commit rate at dimension `D > 0` is
   `maxRate bath P D = P / ((1/2) * (k_B T ln 2) * D^(9/8))`, which is strictly decreasing in `D > 0`
   for `P > 0`. The coordinate throughput `D * maxRate bath P D = (2 P / (k_B T ln 2)) * D^(-1/8)`
   and joint coordinates per unit heat `D / commitHeatFloor bath D = (2 / (k_B T ln 2)) * D^(-1/8)`
   are both strictly decreasing in `D > 0`, whereas coordinates per unit heat for `k > 0` serial
   unit-dimension commits (`D = 1` each) equals the constant `2 / (k_B T ln 2)`.
3. **Two engines at equal power (`maxRate_ratio`, `two_engines_same_power`):**
   For `0 < P` and `0 < D₁ < D₂`, the smaller-dimension engine commits more frequently by the exact
   factor `(D₂ / D₁)^(9/8) > 1`.
4. **Serial depth versus joint width (`maxRepresentableDim`, `powerFloor_le_iff_le_maxRepresentableDim`,
   `recorded_dim_le_maxRepresentableDim`, `serialTime`, `no_admissible_joint_commit_of_dim_lt`,
   `serial_depth_vs_joint_width`):**
   Under power budget `P ≥ 0` and commit rate `f > 0`, a nonnegative dimension `D` satisfies
   `powerFloor bath f D ≤ P` if and only if `D ≤ maxRepresentableDim bath P f`, where
   `maxRepresentableDim bath P f = (2 P / (f * k_B T ln 2))^(8/9)` (and identically for a single-commit
   heat budget `E = P / f`). A task requiring `S` successive commits of dimension `D₁` at rate `f₁`
   takes duration `S / f₁` (bounded below by `S / maxRate bath P D₁` for any admissible rate),
   whereas a task requiring one joint commit of dimension `D₂` has no admissible commit whenever
   `maxRepresentableDim bath P f < D₂`.
5. **Configuration count of alignment (`card_phaseConfigs`, `card_alignedConfigs`,
   `alignedFraction_eq`, `configsPerAligned_eq`, `configsPerAligned_strictMonoOn`,
   `alignedFraction_strictAntiOn`):**
   With no time parameter, `N` phases on an `m`-position grid (`Fin N → Fin m`) have `m^N` total
   configurations. For `1 ≤ N`, exactly `m` configurations have all `N` phases equal (`IsAligned`),
   so for `1 ≤ N` and `1 ≤ m` the aligned fraction is `m^(1 - N)` and the ratio of total to aligned
   configurations is `m^(N - 1)`, which is strictly increasing in `N ≥ 1` whenever `2 ≤ m`.
6. **Minimum lock population (`lockPopulation`, `lockPopulation_le_sum_pools`,
   `lockPopulation_and_alignedFraction`, `lockPopulation_pools_and_alignedFraction`):**
   Defining `lockPopulation N := N * N` for an order-`N` lock built from `N` pools each carrying at
   least `N` distinct local frequencies gives total population `N²` (a lower bound on the sum of
   pool sizes) alongside the aligned fraction `m^(1 - N)` for `1 ≤ N` and `1 ≤ m`.
7. **Combined summary (`rate_dimension_tradeoff`):**
   Collects items 1–5 in one explicit theorem.

THESIS: a fast engine of modest dimension wins tasks that are long chains of small commits; a slow
engine of large dimension is needed for commits that are jointly wide; waiting for alignment is a
count of configurations, not a duration.
-/

namespace Unification.RateDimension

open Finset
open scoped BigOperators

/-! ### Section 1: Power Budget and Monotonicity -/

section Budget

/-- Thermal erasure heat unit `k_B T ln 2` of a bath. -/
noncomputable def bitUnit (bath : Landauer.ThermalBath) : ℝ :=
  bath.kT * Real.log 2

/-- Positivity of the thermal erasure heat unit `k_B T ln 2 > 0`. -/
theorem bitUnit_pos (bath : Landauer.ThermalBath) : 0 < bitUnit bath :=
  mul_pos bath.kT_pos (Real.log_pos one_lt_two)

/-- Per-commit heat floor `(1/2) * (k_B T ln 2) * D^(9/8)` for a recorded commit of dimension `D`. -/
noncomputable def commitHeatFloor (bath : Landauer.ThermalBath) (D : ℝ) : ℝ :=
  (1 / 2 : ℝ) * bitUnit bath * D ^ (9 / 8 : ℝ)

/-- Positivity of `commitHeatFloor` for `D > 0`. -/
theorem commitHeatFloor_pos (bath : Landauer.ThermalBath) {D : ℝ} (hD : 0 < D) :
    0 < commitHeatFloor bath D :=
  mul_pos (mul_pos (by norm_num) (bitUnit_pos bath)) (Real.rpow_pos_of_pos hD _)

/-- At unit dimension `D = 1`, the per-commit heat floor is `(1/2) * (k_B T ln 2)`. -/
theorem commitHeatFloor_one (bath : Landauer.ThermalBath) :
    commitHeatFloor bath 1 = (1 / 2 : ℝ) * bitUnit bath := by
  simp [commitHeatFloor]

/-- Power floor `f * (1/2) * (k_B T ln 2) * D^(9/8)` for committing dimension `D` at rate `f`. -/
noncomputable def powerFloor (bath : Landauer.ThermalBath) (f D : ℝ) : ℝ :=
  f * ((1 / 2 : ℝ) * (bath.kT * Real.log 2) * D ^ (9 / 8 : ℝ))

/-- `powerFloor` equals commit rate times `commitHeatFloor`. -/
theorem powerFloor_eq_mul_commitHeatFloor (bath : Landauer.ThermalBath) (f D : ℝ) :
    powerFloor bath f D = f * commitHeatFloor bath D :=
  rfl

/-- Exact exponent conversion for an `n × n` state of dimension `D = n²`:
`(n²)^(9/8) = n^(9/4)`. -/
theorem sq_rpow_nine_eighths (n : ℕ) :
    (((n * n : ℕ) : ℝ)) ^ (9 / 8 : ℝ) = ((n : ℝ)) ^ (9 / 4 : ℝ) := by
  have hsq : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq, Nat.cast_mul]
  rw [hsq, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-- Per-commit heat floor in terms of state dimension `D = n²` for a recorded smooth `n × n`
matrix-multiplication circuit, keeping the matrix-multiplication rank lower bound explicit. -/
theorem recorded_commit_heat_floor {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : PhysicalMatMulFloor.JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : RecordPrice.PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset) :
    commitHeatFloor bath ((n * n : ℕ) : ℝ) ≤ rec.run.totalHeat := by
  have h := (PhysicalMatMulFloor.recorded_smooth_matmul_heat_floor
    hn rankLower C out hcomp rec hUniform).2
  rw [commitHeatFloor, bitUnit, sq_rpow_nine_eighths]
  exact h

/-- Power budget floor for a system holding an `n × n` state (`D = n²`) and committing at rate
`f ≥ 0` under the recorded smooth matrix-multiplication floor (rank hypothesis kept explicit). -/
theorem recorded_commit_power_floor {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : PhysicalMatMulFloor.JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : RecordPrice.PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {f : ℝ} (hf : 0 ≤ f) :
    powerFloor bath f ((n * n : ℕ) : ℝ) ≤ f * rec.run.totalHeat := by
  rw [powerFloor_eq_mul_commitHeatFloor]
  exact mul_le_mul_of_nonneg_left
    (recorded_commit_heat_floor hn rankLower C out hcomp rec hUniform) hf

/-- Average-power floor for `N ≥ 1` persistent recorded commits of an `n × n` state (`D = n²`)
completed over duration `T > 0` at commit rate `f = N / T`, directly from
`PhysicalMatMulFloor.persistent_multiTick_matmul_per_tick_floor`. -/
theorem persistent_multiTick_power_floor {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {n R N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : PhysicalMatMulFloor.JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (run : PhysicalMatMulFloor.PersistentMultiTickCutRun Mem bath R N)
    {T : ℝ} (hT : 0 < T) :
    powerFloor bath ((N : ℝ) / T) ((n * n : ℕ) : ℝ) ≤ run.totalHeat / T := by
  have htick := (PhysicalMatMulFloor.persistent_multiTick_matmul_per_tick_floor
    hn hN rankLower C out hcomp run).2
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hmul := mul_le_mul_of_nonneg_left htick (div_nonneg hNpos.le hT.le)
  have havg : ((N : ℝ) / T) * (run.totalHeat / (N : ℝ)) = run.totalHeat / T := by
    field_simp [hNpos.ne', hT.ne']
  rw [havg] at hmul
  rw [powerFloor, sq_rpow_nine_eighths]
  exact hmul

/-- For fixed positive dimension `D > 0`, `powerFloor bath f D` is strictly increasing in the
commit rate `f`. -/
theorem powerFloor_strictMono_rate (bath : Landauer.ThermalBath) {D : ℝ} (hD : 0 < D) :
    StrictMono (fun f => powerFloor bath f D) := by
  intro f₁ f₂ hlt
  dsimp only
  rw [powerFloor_eq_mul_commitHeatFloor, powerFloor_eq_mul_commitHeatFloor]
  exact mul_lt_mul_of_pos_right hlt (commitHeatFloor_pos bath hD)

/-- For fixed positive commit rate `f > 0`, `powerFloor bath f D` is strictly increasing in the
dimension `D ≥ 0`. -/
theorem powerFloor_strictMonoOn_dim (bath : Landauer.ThermalBath) {f : ℝ} (hf : 0 < f) :
    StrictMonoOn (fun D => powerFloor bath f D) (Set.Ici 0) := by
  intro D₁ hD₁ D₂ _ hlt
  have hpow : D₁ ^ (9 / 8 : ℝ) < D₂ ^ (9 / 8 : ℝ) :=
    Real.rpow_lt_rpow hD₁ hlt (by norm_num)
  have hc : 0 < f * ((1 / 2 : ℝ) * bitUnit bath) :=
    mul_pos hf (mul_pos (by norm_num) (bitUnit_pos bath))
  have hmul := mul_lt_mul_of_pos_left hpow hc
  calc
    powerFloor bath f D₁
      = f * ((1 / 2 : ℝ) * bitUnit bath) * D₁ ^ (9 / 8 : ℝ) := by
          unfold powerFloor bitUnit; ring
    _ < f * ((1 / 2 : ℝ) * bitUnit bath) * D₂ ^ (9 / 8 : ℝ) := hmul
    _ = powerFloor bath f D₂ := by
          unfold powerFloor bitUnit; ring

end Budget

/-! ### Section 2: Iso-Power Curve and Serial vs. Joint Efficiency -/

section IsoPower

/-- Largest commit rate sustainable at power `P` and dimension `D`:
`maxRate bath P D = P / ((1/2) * (k_B T ln 2) * D^(9/8))`. -/
noncomputable def maxRate (bath : Landauer.ThermalBath) (P D : ℝ) : ℝ :=
  P / ((1 / 2 : ℝ) * (bath.kT * Real.log 2) * D ^ (9 / 8 : ℝ))

/-- `maxRate` equals `P / commitHeatFloor bath D`. -/
theorem maxRate_eq_div_commitHeatFloor (bath : Landauer.ThermalBath) (P D : ℝ) :
    maxRate bath P D = P / commitHeatFloor bath D :=
  rfl

/-- Positivity of `maxRate` for `P > 0` and `D > 0`. -/
theorem maxRate_pos (bath : Landauer.ThermalBath) {P D : ℝ} (hP : 0 < P) (hD : 0 < D) :
    0 < maxRate bath P D :=
  div_pos hP (commitHeatFloor_pos bath hD)

/-- For `D > 0`, a rate `f` satisfies the power budget `powerFloor bath f D ≤ P` if and only if
`f ≤ maxRate bath P D`. -/
theorem powerFloor_le_iff_le_maxRate (bath : Landauer.ThermalBath) {P f D : ℝ} (hD : 0 < D) :
    powerFloor bath f D ≤ P ↔ f ≤ maxRate bath P D := by
  rw [powerFloor_eq_mul_commitHeatFloor, maxRate_eq_div_commitHeatFloor]
  exact (le_div_iff₀ (commitHeatFloor_pos bath hD)).symm

/-- `maxRate bath P D` lies exactly on the iso-power curve `powerFloor = P` for `D > 0`. -/
theorem powerFloor_maxRate (bath : Landauer.ThermalBath) (P : ℝ) {D : ℝ} (hD : 0 < D) :
    powerFloor bath (maxRate bath P D) D = P := by
  rw [powerFloor_eq_mul_commitHeatFloor, maxRate_eq_div_commitHeatFloor]
  exact div_mul_cancel₀ P (commitHeatFloor_pos bath hD).ne'

/-- At fixed power `P` and dimension `D > 0`, `maxRate bath P D` is the greatest admissible rate. -/
theorem maxRate_isGreatest (bath : Landauer.ThermalBath) (P : ℝ) {D : ℝ} (hD : 0 < D) :
    IsGreatest {f : ℝ | powerFloor bath f D ≤ P} (maxRate bath P D) := by
  refine ⟨?_, ?_⟩
  · change powerFloor bath (maxRate bath P D) D ≤ P
    rw [powerFloor_maxRate bath P hD]
  · intro f hf
    exact (powerFloor_le_iff_le_maxRate bath hD).mp hf

/-- At fixed power `P > 0`, the maximum commit rate is strictly decreasing in dimension `D > 0`. -/
theorem maxRate_strictAntiOn_dim (bath : Landauer.ThermalBath) {P : ℝ} (hP : 0 < P) :
    StrictAntiOn (fun D => maxRate bath P D) (Set.Ioi 0) := by
  intro D₁ hD₁ D₂ _ hlt
  dsimp only
  have hD₁_pos : 0 < D₁ := hD₁
  have hfloor_lt : commitHeatFloor bath D₁ < commitHeatFloor bath D₂ := by
    have hpow : D₁ ^ (9 / 8 : ℝ) < D₂ ^ (9 / 8 : ℝ) :=
      Real.rpow_lt_rpow hD₁_pos.le hlt (by norm_num)
    exact mul_lt_mul_of_pos_left hpow (mul_pos (by norm_num) (bitUnit_pos bath))
  rw [maxRate_eq_div_commitHeatFloor, maxRate_eq_div_commitHeatFloor]
  exact div_lt_div_of_pos_left hP (commitHeatFloor_pos bath hD₁_pos) hfloor_lt

/-- Coordinates committed per unit time along the iso-power curve: `D * maxRate bath P D`. -/
noncomputable def coordThroughput (bath : Landauer.ThermalBath) (P D : ℝ) : ℝ :=
  D * maxRate bath P D

/-- Exact iso-power coordinate throughput formula:
`D * maxRate bath P D = (2 P / (k_B T ln 2)) * D^(-1/8)` for `D > 0`. -/
theorem coordThroughput_eq (bath : Landauer.ThermalBath) (P : ℝ) {D : ℝ} (hD : 0 < D) :
    coordThroughput bath P D = (2 * P / bitUnit bath) * D ^ (-(1 / 8 : ℝ)) := by
  have hL : bitUnit bath ≠ 0 := (bitUnit_pos bath).ne'
  have hpow : D ^ (9 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  have hsub : D / D ^ (9 / 8 : ℝ) = D ^ (-(1 / 8 : ℝ)) := by
    calc
      D / D ^ (9 / 8 : ℝ) = D ^ (1 : ℝ) / D ^ (9 / 8 : ℝ) := by rw [Real.rpow_one]
      _ = D ^ ((1 : ℝ) - 9 / 8) := (Real.rpow_sub hD 1 (9 / 8)).symm
      _ = D ^ (-(1 / 8 : ℝ)) := by norm_num
  unfold coordThroughput maxRate bitUnit at *
  calc
    D * (P / ((1 / 2 : ℝ) * (bath.kT * Real.log 2) * D ^ (9 / 8 : ℝ)))
      = (2 * P / (bath.kT * Real.log 2)) * (D / D ^ (9 / 8 : ℝ)) := by
          field_simp [hL, hpow]
    _ = (2 * P / (bath.kT * Real.log 2)) * D ^ (-(1 / 8 : ℝ)) := by rw [hsub]

/-- At fixed power `P > 0`, coordinate throughput `D * maxRate bath P D` is strictly decreasing
in dimension `D > 0`. -/
theorem coordThroughput_strictAntiOn (bath : Landauer.ThermalBath) {P : ℝ} (hP : 0 < P) :
    StrictAntiOn (fun D => coordThroughput bath P D) (Set.Ioi 0) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  dsimp only
  have hD₁_pos : 0 < D₁ := hD₁
  have hD₂_pos : 0 < D₂ := hD₂
  rw [coordThroughput_eq bath P hD₁_pos, coordThroughput_eq bath P hD₂_pos,
    Real.rpow_neg hD₁_pos.le, Real.rpow_neg hD₂_pos.le]
  have hpow_lt : D₁ ^ (1 / 8 : ℝ) < D₂ ^ (1 / 8 : ℝ) :=
    Real.rpow_lt_rpow hD₁_pos.le hlt (by norm_num)
  have hinv_lt : (D₂ ^ (1 / 8 : ℝ))⁻¹ < (D₁ ^ (1 / 8 : ℝ))⁻¹ :=
    inv_strictAnti₀ (Real.rpow_pos_of_pos hD₁_pos _) hpow_lt
  have hcoeff : 0 < 2 * P / bitUnit bath := div_pos (by linarith) (bitUnit_pos bath)
  exact mul_lt_mul_of_pos_left hinv_lt hcoeff

/-- Coordinates committed per unit heat at the floor for a joint commit of dimension `D`:
`D / commitHeatFloor bath D`. -/
noncomputable def coordPerHeat (bath : Landauer.ThermalBath) (D : ℝ) : ℝ :=
  D / commitHeatFloor bath D

/-- Exact joint coordinates per unit heat:
`D / commitHeatFloor bath D = (2 / (k_B T ln 2)) * D^(-1/8)` for `D > 0`. -/
theorem coordPerHeat_eq (bath : Landauer.ThermalBath) {D : ℝ} (hD : 0 < D) :
    coordPerHeat bath D = (2 / bitUnit bath) * D ^ (-(1 / 8 : ℝ)) := by
  have h := coordThroughput_eq bath 1 hD
  simpa [coordPerHeat, coordThroughput, maxRate_eq_div_commitHeatFloor, div_eq_mul_inv] using h

/-- Joint coordinates per unit heat is strictly decreasing in dimension `D > 0`. -/
theorem coordPerHeat_strictAntiOn (bath : Landauer.ThermalBath) :
    StrictAntiOn (coordPerHeat bath) (Set.Ioi 0) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  have h := coordThroughput_strictAntiOn bath one_pos hD₁ hD₂ hlt
  simpa [coordPerHeat, coordThroughput, maxRate_eq_div_commitHeatFloor, div_eq_mul_inv] using h

/-- Coordinates per unit heat for `k` serial commits of dimension `D = 1` each:
`k` total coordinates over `k * commitHeatFloor bath 1` total heat. -/
noncomputable def serialCoordPerHeat (bath : Landauer.ThermalBath) (k : ℝ) : ℝ :=
  k / (k * commitHeatFloor bath 1)

/-- For any positive number `k > 0` of serial unit-dimension commits (`D = 1` each), coordinates
per unit heat is constant and equal to `2 / (k_B T ln 2)`. -/
theorem serialCoordPerHeat_eq_const (bath : Landauer.ThermalBath) {k : ℝ} (hk : 0 < k) :
    serialCoordPerHeat bath k = 2 / bitUnit bath := by
  have hL : bitUnit bath ≠ 0 := (bitUnit_pos bath).ne'
  unfold serialCoordPerHeat
  rw [commitHeatFloor_one]
  field_simp [hk.ne', hL]

/-- Iso-power summary contrasting joint dimension scaling against serial unit-dimension commits:
at fixed power `P > 0`, maximum commit rate and coordinate throughput
`D * f = (2 P / (k_B T ln 2)) * D^(-1/8)` both fall strictly as `D > 0` rises, and joint
coordinates per unit heat falls strictly as `D^(-1/8)`, while serial `D = 1` commits achieve the
constant rate `2 / (k_B T ln 2)` of coordinates per unit heat for every `k > 0`. -/
theorem isoPower_throughput_vs_serial (bath : Landauer.ThermalBath) {P : ℝ} (hP : 0 < P) :
    StrictAntiOn (fun D => maxRate bath P D) (Set.Ioi 0) ∧
    (∀ D : ℝ, 0 < D → coordThroughput bath P D = (2 * P / bitUnit bath) * D ^ (-(1 / 8 : ℝ))) ∧
    StrictAntiOn (fun D => coordThroughput bath P D) (Set.Ioi 0) ∧
    StrictAntiOn (coordPerHeat bath) (Set.Ioi 0) ∧
    (∀ k : ℝ, 0 < k → serialCoordPerHeat bath k = 2 / bitUnit bath) :=
  ⟨maxRate_strictAntiOn_dim bath hP,
   fun _ hD => coordThroughput_eq bath P hD,
   coordThroughput_strictAntiOn bath hP,
   coordPerHeat_strictAntiOn bath,
   fun _ hk => serialCoordPerHeat_eq_const bath hk⟩

end IsoPower

/-! ### Section 3: Two Engines at the Same Power -/

section TwoEngines

/-- Ratio of iso-power commit rates for two engines at the same power `P > 0`:
`maxRate bath P D₁ / maxRate bath P D₂ = (D₂ / D₁)^(9/8)`. -/
theorem maxRate_ratio (bath : Landauer.ThermalBath) {P D₁ D₂ : ℝ}
    (hP : 0 < P) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    maxRate bath P D₁ / maxRate bath P D₂ = (D₂ / D₁) ^ (9 / 8 : ℝ) := by
  have hkT : bath.kT ≠ 0 := bath.kT_pos.ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h1 : D₁ ^ (9 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD₁ _).ne'
  have h2 : D₂ ^ (9 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD₂ _).ne'
  rw [Real.div_rpow hD₂.le hD₁.le]
  unfold maxRate
  field_simp [hP.ne', hkT, hlog, h1, h2]

/-- Two engines operating at the same power `P > 0` with `0 < D₁ < D₂`: the smaller-dimension
engine commits more often by the exact factor `(D₂ / D₁)^(9/8) > 1`. -/
theorem two_engines_same_power (bath : Landauer.ThermalBath) {P D₁ D₂ : ℝ}
    (hP : 0 < P) (hD₁ : 0 < D₁) (hlt : D₁ < D₂) :
    maxRate bath P D₁ / maxRate bath P D₂ = (D₂ / D₁) ^ (9 / 8 : ℝ) ∧
    1 < (D₂ / D₁) ^ (9 / 8 : ℝ) ∧
    maxRate bath P D₁ = (D₂ / D₁) ^ (9 / 8 : ℝ) * maxRate bath P D₂ := by
  have hD₂ : 0 < D₂ := hD₁.trans hlt
  have hratio := maxRate_ratio bath hP hD₁ hD₂
  have hgt1 : 1 < D₂ / D₁ := (one_lt_div hD₁).mpr hlt
  have hfac : 1 < (D₂ / D₁) ^ (9 / 8 : ℝ) := by
    have h := Real.rpow_lt_rpow zero_le_one hgt1 (by norm_num : (0 : ℝ) < 9 / 8)
    simpa using h
  have hf2 : maxRate bath P D₂ ≠ 0 := (maxRate_pos bath hP hD₂).ne'
  refine ⟨hratio, hfac, ?_⟩
  exact (div_eq_iff hf2).mp hratio

end TwoEngines

/-! ### Section 4: Serial Depth Versus Joint Width -/

section SerialVsJoint

/-- Largest representable dimension under a single-commit heat budget `E`:
`D_max(E) = (2 E / (k_B T ln 2))^(8/9)`. -/
noncomputable def maxRepresentableDimEnergy (bath : Landauer.ThermalBath) (E : ℝ) : ℝ :=
  (2 * E / bitUnit bath) ^ (8 / 9 : ℝ)

/-- Largest representable dimension under power budget `P` and commit rate `f`:
`D_max(P, f) = (2 P / (f * k_B T ln 2))^(8/9)`. -/
noncomputable def maxRepresentableDim (bath : Landauer.ThermalBath) (P f : ℝ) : ℝ :=
  (2 * P / (f * bitUnit bath)) ^ (8 / 9 : ℝ)

/-- The power-and-rate representable-dimension bound coincides with the per-commit energy bound at
`E = P / f`. -/
theorem maxRepresentableDim_eq_energy (bath : Landauer.ThermalBath) (P f : ℝ) :
    maxRepresentableDim bath P f = maxRepresentableDimEnergy bath (P / f) := by
  unfold maxRepresentableDim maxRepresentableDimEnergy
  congr 1
  ring

/-- Nonnegativity of `maxRepresentableDimEnergy` for `E ≥ 0`. -/
theorem maxRepresentableDimEnergy_nonneg (bath : Landauer.ThermalBath) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ maxRepresentableDimEnergy bath E :=
  Real.rpow_nonneg (div_nonneg (by linarith) (bitUnit_pos bath).le) _

/-- Nonnegativity of `maxRepresentableDim` for `P ≥ 0` and `f > 0`. -/
theorem maxRepresentableDim_nonneg (bath : Landauer.ThermalBath) {P f : ℝ}
    (hP : 0 ≤ P) (hf : 0 < f) :
    0 ≤ maxRepresentableDim bath P f :=
  Real.rpow_nonneg (div_nonneg (by linarith) (mul_pos hf (bitUnit_pos bath)).le) _

/-- Represented-dimension bound under a per-commit heat budget `E ≥ 0`: for `D ≥ 0`,
`commitHeatFloor bath D ≤ E ↔ D ≤ maxRepresentableDimEnergy bath E`. -/
theorem commitHeatFloor_le_iff_le_maxRepresentableDimEnergy (bath : Landauer.ThermalBath)
    {E D : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D) :
    commitHeatFloor bath D ≤ E ↔ D ≤ maxRepresentableDimEnergy bath E := by
  have hL : 0 < bitUnit bath := bitUnit_pos bath
  have hbase_nn : 0 ≤ 2 * E / bitUnit bath := div_nonneg (by linarith) hL.le
  have hstep : commitHeatFloor bath D ≤ E ↔ D ^ (9 / 8 : ℝ) ≤ 2 * E / bitUnit bath := by
    unfold commitHeatFloor
    rw [le_div_iff₀ hL]
    constructor <;> intro h <;> linarith
  rw [hstep]
  unfold maxRepresentableDimEnergy
  constructor
  · intro hle
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hD _) hle (by norm_num : (0 : ℝ) ≤ 8 / 9)
    rw [← Real.rpow_mul hD] at hpow
    have hexp : (9 / 8 : ℝ) * (8 / 9 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at hpow
    exact hpow
  · intro hle
    have hpow := Real.rpow_le_rpow hD hle (by norm_num : (0 : ℝ) ≤ 9 / 8)
    rw [← Real.rpow_mul hbase_nn] at hpow
    have hexp : (8 / 9 : ℝ) * (9 / 8 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at hpow
    exact hpow

/-- Represented-dimension bound under power budget `P ≥ 0` and commit rate `f > 0`: for `D ≥ 0`,
`powerFloor bath f D ≤ P ↔ D ≤ maxRepresentableDim bath P f`. -/
theorem powerFloor_le_iff_le_maxRepresentableDim (bath : Landauer.ThermalBath)
    {P f D : ℝ} (hP : 0 ≤ P) (hf : 0 < f) (hD : 0 ≤ D) :
    powerFloor bath f D ≤ P ↔ D ≤ maxRepresentableDim bath P f := by
  rw [powerFloor_eq_mul_commitHeatFloor, maxRepresentableDim_eq_energy]
  have hE : 0 ≤ P / f := div_nonneg hP hf.le
  rw [← commitHeatFloor_le_iff_le_maxRepresentableDimEnergy bath hE hD]
  rw [le_div_iff₀ hf, mul_comm]

/-- `maxRepresentableDim bath P f` is the greatest nonnegative dimension admissible under power
budget `P ≥ 0` at commit rate `f > 0`. -/
theorem maxRepresentableDim_isGreatest (bath : Landauer.ThermalBath) {P f : ℝ}
    (hP : 0 ≤ P) (hf : 0 < f) :
    IsGreatest {D : ℝ | 0 ≤ D ∧ powerFloor bath f D ≤ P} (maxRepresentableDim bath P f) := by
  have hnn := maxRepresentableDim_nonneg bath hP hf
  refine ⟨⟨hnn, (powerFloor_le_iff_le_maxRepresentableDim bath hP hf hnn).mpr le_rfl⟩, ?_⟩
  intro D hD
  exact (powerFloor_le_iff_le_maxRepresentableDim bath hP hf hD.1).mp hD.2

/-- Concrete recorded-circuit represented-dimension bound: any recorded smooth `n × n` commit
(`2 ≤ n`, `D = n²`) running at rate `f > 0` within power budget `P` (`f * totalHeat ≤ P`) satisfies
`n² ≤ maxRepresentableDim bath P f`. -/
theorem recorded_dim_le_maxRepresentableDim {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : PhysicalMatMulFloor.JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : RecordPrice.PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {P f : ℝ} (hP : 0 ≤ P) (hf : 0 < f) (hbudget : f * rec.run.totalHeat ≤ P) :
    ((n * n : ℕ) : ℝ) ≤ maxRepresentableDim bath P f := by
  have hfloor := (recorded_commit_power_floor hn rankLower C out hcomp rec hUniform hf.le).trans
    hbudget
  exact (powerFloor_le_iff_le_maxRepresentableDim bath hP hf (Nat.cast_nonneg _)).mp hfloor

/-- Duration `S / f` of a serial task consisting of `S` successive commits at rate `f`. -/
noncomputable def serialTime (S f : ℝ) : ℝ :=
  S / f

/-- At the iso-power rate `maxRate bath P D₁`, `S` successive commits take
`S * commitHeatFloor bath D₁ / P`. -/
theorem serialTime_maxRate (bath : Landauer.ThermalBath) {P D₁ : ℝ} (S : ℝ)
    (hP : 0 < P) (hD₁ : 0 < D₁) :
    serialTime S (maxRate bath P D₁) = S * commitHeatFloor bath D₁ / P := by
  have hfl : commitHeatFloor bath D₁ ≠ 0 := (commitHeatFloor_pos bath hD₁).ne'
  unfold serialTime maxRate
  rw [show ((1 / 2 : ℝ) * (bath.kT * Real.log 2) * D₁ ^ (9 / 8 : ℝ)) =
      commitHeatFloor bath D₁ from rfl]
  field_simp [hP.ne', hfl]

/-- Any admissible rate `f₁ > 0` for dimension `D₁ > 0` under power `P` takes at least as long as
the iso-power rate `maxRate bath P D₁` for `S ≥ 0` successive commits. -/
theorem serialTime_ge_of_admissible (bath : Landauer.ThermalBath) {P f₁ D₁ S : ℝ}
    (hS : 0 ≤ S) (hD₁ : 0 < D₁) (hf₁ : 0 < f₁) (hadm : powerFloor bath f₁ D₁ ≤ P) :
    serialTime S (maxRate bath P D₁) ≤ serialTime S f₁ := by
  have hle : f₁ ≤ maxRate bath P D₁ := (powerFloor_le_iff_le_maxRate bath hD₁).mp hadm
  unfold serialTime
  exact div_le_div_of_nonneg_left hS hf₁ hle

/-- Joint-width impossibility under power budget `P ≥ 0` and rate `f > 0`: if the engine's largest
representable dimension `maxRepresentableDim bath P f` is strictly below `D₂`, then no commit of
dimension `D ≥ D₂` at any rate `f' ≥ f` is admissible under `P`. -/
theorem no_admissible_joint_commit_of_dim_lt (bath : Landauer.ThermalBath) {P f D₂ : ℝ}
    (hP : 0 ≤ P) (hf : 0 < f) (hD₂ : 0 ≤ D₂) (hlt : maxRepresentableDim bath P f < D₂) :
    ∀ {f' D : ℝ}, f ≤ f' → D₂ ≤ D → ¬ (powerFloor bath f' D ≤ P) := by
  intro f' D hf' hD hadm
  have hD_pos : 0 < D := (maxRepresentableDim_nonneg bath hP hf).trans_lt (hlt.trans_le hD)
  have h1 : powerFloor bath f D ≤ powerFloor bath f' D := by
    rw [powerFloor_eq_mul_commitHeatFloor, powerFloor_eq_mul_commitHeatFloor]
    exact mul_le_mul_of_nonneg_right hf' (commitHeatFloor_pos bath hD_pos).le
  have h2 : D ≤ maxRepresentableDim bath P f :=
    (powerFloor_le_iff_le_maxRepresentableDim bath hP hf (hD₂.trans hD)).mp (h1.trans hadm)
  linarith

/-- Joint-width impossibility under a single-commit heat budget `E ≥ 0`: if
`maxRepresentableDimEnergy bath E < D₂`, then no commit of dimension `D ≥ D₂` is admissible under
heat budget `E`. -/
theorem no_admissible_joint_commit_energy_of_dim_lt (bath : Landauer.ThermalBath) {E D₂ : ℝ}
    (hE : 0 ≤ E) (hD₂ : 0 ≤ D₂) (hlt : maxRepresentableDimEnergy bath E < D₂) :
    ∀ {D : ℝ}, D₂ ≤ D → ¬ (commitHeatFloor bath D ≤ E) := by
  intro D hD hadm
  have hle : D ≤ maxRepresentableDimEnergy bath E :=
    (commitHeatFloor_le_iff_le_maxRepresentableDimEnergy bath hE (hD₂.trans hD)).mp hadm
  linarith

/-- Serial depth versus joint width:
1. A serial task of `S ≥ 0` successive commits of dimension `D₁ > 0` at any admissible rate `f₁ > 0`
   takes `serialTime S f₁ = S / f₁`, bounded below by `S / maxRate bath P D₁`.
2. A task needing a single joint commit of dimension `D₂ ≥ 0` cannot be completed at rate `f_req > 0`
   under power budget `P ≥ 0` whenever `maxRepresentableDim bath P f_req < D₂`. -/
theorem serial_depth_vs_joint_width (bath : Landauer.ThermalBath) {P f₁ f_req D₁ D₂ S : ℝ}
    (hP : 0 ≤ P) (hS : 0 ≤ S) (hD₁ : 0 < D₁) (hf₁ : 0 < f₁) (hadm₁ : powerFloor bath f₁ D₁ ≤ P)
    (hf_req : 0 < f_req) (hD₂ : 0 ≤ D₂) (hsmall : maxRepresentableDim bath P f_req < D₂) :
    serialTime S f₁ = S / f₁ ∧
    serialTime S (maxRate bath P D₁) ≤ serialTime S f₁ ∧
    ¬ (powerFloor bath f_req D₂ ≤ P) :=
  ⟨rfl,
   serialTime_ge_of_admissible bath hS hD₁ hf₁ hadm₁,
   no_admissible_joint_commit_of_dim_lt bath hP hf_req hD₂ hsmall le_rfl le_rfl⟩

end SerialVsJoint

/-! ### Section 5: Count Form of Alignment (No Time Parameter) -/

section AlignmentCount

/-- Predicate that all `N` phases on an `m`-position grid agree. -/
def IsAligned {N m : ℕ} (x : Fin N → Fin m) : Prop :=
  ∀ i j : Fin N, x i = x j

instance instDecidablePredIsAligned (N m : ℕ) : DecidablePred (@IsAligned N m) :=
  fun x => inferInstanceAs (Decidable (∀ i j : Fin N, x i = x j))

/-- Total number of configurations of `N` phases on a grid of `m` positions each is `m ^ N`. -/
theorem card_phaseConfigs (N m : ℕ) :
    Fintype.card (Fin N → Fin m) = m ^ N := by
  simp [Fintype.card_fin]

/-- For `N ≥ 1`, aligned phase configurations on an `m`-position grid are in bijection with
`Fin m` (evaluating at phase `0` recovers the common grid position). -/
def alignedEquiv {N m : ℕ} (hN : 0 < N) :
    Fin m ≃ {x : Fin N → Fin m // IsAligned x} where
  toFun a := ⟨fun _ => a, fun _ _ => rfl⟩
  invFun x := x.1 ⟨0, hN⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (funext fun i => x.2 ⟨0, hN⟩ i)

/-- For `N ≥ 1` phases on an `m`-position grid, the number of aligned configurations is `m`.
(Note: the hypothesis `0 < N` excludes the empty family `N = 0`, which has `1` vacuously aligned
configuration regardless of `m`.) -/
theorem card_alignedConfigs {N m : ℕ} (hN : 0 < N) :
    Fintype.card {x : Fin N → Fin m // IsAligned x} = m := by
  rw [← Fintype.card_congr (alignedEquiv hN), Fintype.card_fin]

/-- Exact integer factorization for `N ≥ 1`: total configurations equal `m^(N - 1)` times the
aligned configuration count. -/
theorem card_phaseConfigs_eq_mul_card_aligned {N m : ℕ} (hN : 0 < N) :
    Fintype.card (Fin N → Fin m) =
      m ^ (N - 1) * Fintype.card {x : Fin N → Fin m // IsAligned x} := by
  rw [card_phaseConfigs, card_alignedConfigs hN, ← Nat.pow_succ, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hN]

/-- Fraction of grid configurations in which all `N` phases agree. -/
noncomputable def alignedFraction (N m : ℕ) : ℝ :=
  (Fintype.card {x : Fin N → Fin m // IsAligned x} : ℝ) /
    (Fintype.card (Fin N → Fin m) : ℝ)

/-- Number of grid configurations per aligned configuration. -/
noncomputable def configsPerAligned (N m : ℕ) : ℝ :=
  (Fintype.card (Fin N → Fin m) : ℝ) /
    (Fintype.card {x : Fin N → Fin m // IsAligned x} : ℝ)

/-- For `N ≥ 1` and `m ≥ 1`, the aligned fraction is `m^(1 - N)`. -/
theorem alignedFraction_eq {N m : ℕ} (hN : 0 < N) (hm : 0 < m) :
    alignedFraction N m = (m : ℝ) ^ (1 - (N : ℤ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold alignedFraction
  rw [card_alignedConfigs hN, card_phaseConfigs, Nat.cast_pow]
  calc
    (m : ℝ) / (m : ℝ) ^ N = (m : ℝ) ^ (1 : ℤ) / (m : ℝ) ^ (N : ℤ) := by
        rw [zpow_one, zpow_natCast]
    _ = (m : ℝ) ^ (1 - (N : ℤ)) := (zpow_sub₀ hm0 1 N).symm

/-- For `N ≥ 1` and `m ≥ 1`, the number of configurations per aligned one is `m^(N - 1)`. -/
theorem configsPerAligned_eq {N m : ℕ} (hN : 0 < N) (hm : 0 < m) :
    configsPerAligned N m = (m : ℝ) ^ (N - 1) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold configsPerAligned
  rw [card_phaseConfigs_eq_mul_card_aligned hN, card_alignedConfigs hN, Nat.cast_mul, Nat.cast_pow]
  exact mul_div_cancel_right₀ _ hm0

/-- For `m ≥ 2`, the number of configurations per aligned one `m^(N - 1)` is strictly increasing
in `N ≥ 1`. -/
theorem configsPerAligned_strictMonoOn {m : ℕ} (hm : 2 ≤ m) :
    StrictMonoOn (fun N : ℕ => configsPerAligned N m) (Set.Ici 1) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  dsimp only
  have h1 : 0 < N₁ := hN₁
  have h2 : 0 < N₂ := hN₂
  have hm0 : 0 < m := by omega
  rw [configsPerAligned_eq h1 hm0, configsPerAligned_eq h2 hm0]
  have hnat : m ^ (N₁ - 1) < m ^ (N₂ - 1) :=
    Nat.pow_lt_pow_right (by omega : 1 < m) (by omega : N₁ - 1 < N₂ - 1)
  exact_mod_cast hnat

/-- For `m ≥ 2`, the aligned fraction `m^(1 - N)` is strictly decreasing in `N ≥ 1`. -/
theorem alignedFraction_strictAntiOn {m : ℕ} (hm : 2 ≤ m) :
    StrictAntiOn (fun N : ℕ => alignedFraction N m) (Set.Ici 1) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  dsimp only
  have h1 : 0 < N₁ := hN₁
  have h2 : 0 < N₂ := hN₂
  have hm0 : 0 < m := by omega
  have hinv (N : ℕ) (hN : 0 < N) : alignedFraction N m = (configsPerAligned N m)⁻¹ := by
    unfold alignedFraction configsPerAligned
    rw [inv_div]
  have hpos1 : 0 < configsPerAligned N₁ m := by
    rw [configsPerAligned_eq h1 hm0]
    exact pow_pos (Nat.cast_pos.mpr hm0) _
  rw [hinv N₁ h1, hinv N₂ h2]
  exact inv_strictAnti₀ hpos1 (configsPerAligned_strictMonoOn hm hN₁ hN₂ hlt)

end AlignmentCount

/-! ### Section 6: Minimum Lock Population -/

section LockPopulation

/-- Minimum population of an order-`N` lock composed of `N` pools each with at least `N` distinct
local frequencies. -/
def lockPopulation (N : ℕ) : ℕ :=
  N * N

/-- `lockPopulation N` equals `N²`. -/
theorem lockPopulation_eq_sq (N : ℕ) :
    lockPopulation N = N ^ 2 :=
  (sq N).symm

/-- If each of `N` pools has at least `N` distinct local frequencies, the total population across
the `N` pools is at least `lockPopulation N = N²`. -/
theorem lockPopulation_le_sum_pools {N : ℕ} (poolSize : Fin N → ℕ) (hpool : ∀ i, N ≤ poolSize i) :
    lockPopulation N ≤ ∑ i : Fin N, poolSize i := by
  calc
    lockPopulation N = ∑ _i : Fin N, N := by simp [lockPopulation]
    _ ≤ ∑ i : Fin N, poolSize i := Finset.sum_le_sum fun i _ => hpool i

/-- Joint statement of quadratic minimum lock population and exponential configuration rarity:
for `1 ≤ N` and `1 ≤ m`, `lockPopulation N = N²`, the aligned fraction of `N` phases on an
`m`-position grid is `m^(1 - N)`, and configurations per aligned state equal `m^(N - 1)`. -/
theorem lockPopulation_and_alignedFraction {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    lockPopulation N = N ^ 2 ∧
    alignedFraction N m = (m : ℝ) ^ (1 - (N : ℤ)) ∧
    configsPerAligned N m = (m : ℝ) ^ (N - 1) :=
  ⟨lockPopulation_eq_sq N,
   alignedFraction_eq hN hm,
   configsPerAligned_eq hN hm⟩

/-- Pool-sum form of `lockPopulation_and_alignedFraction`: any `N` pools each containing at least
`N` distinct local frequencies have total population at least `N²`, while the aligned fraction of
`N` phases on an `m`-position grid is `m^(1 - N)`. -/
theorem lockPopulation_pools_and_alignedFraction {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (poolSize : Fin N → ℕ) (hpool : ∀ i, N ≤ poolSize i) :
    lockPopulation N = N ^ 2 ∧
    lockPopulation N ≤ ∑ i : Fin N, poolSize i ∧
    alignedFraction N m = (m : ℝ) ^ (1 - (N : ℤ)) ∧
    configsPerAligned N m = (m : ℝ) ^ (N - 1) :=
  ⟨lockPopulation_eq_sq N,
   lockPopulation_le_sum_pools poolSize hpool,
   alignedFraction_eq hN hm,
   configsPerAligned_eq hN hm⟩

end LockPopulation

/-! ### Section 7: Closing Theorem Collecting 1–5 -/

/-- Combined statement of items 1–5 with all hypotheses explicit:
1. **Budget floor and monotonicity:** a recorded smooth `n × n` commit (`D = n²`, `2 ≤ n`) under
   `rankLower` and `UniformCellReset` committing at rate `f ≥ 0` obeys
   `powerFloor bath f n² ≤ f * rec.run.totalHeat`, and `powerFloor` is strictly increasing in rate
   (for `D₁ > 0`) and in dimension `D ≥ 0` (for `f_req > 0`).
2. **Iso-power curve and serial constancy:** at power `P > 0`, `maxRate bath P D₁` is the largest
   admissible rate at `D₁`, rate and coordinate throughput `D * f = (2 P / (k_B T ln 2)) * D^(-1/8)`
   fall strictly from `D₁` to `D₂ > D₁`, while coordinates per unit heat for `k > 0` serial `D = 1`
   commits is the constant `2 / (k_B T ln 2)`.
3. **Two engines at equal power:** the smaller-dimension engine (`D₁ < D₂`) commits faster by the
   exact factor `(D₂ / D₁)^(9/8) > 1`.
4. **Serial depth versus joint width:** `S ≥ 0` serial commits of dimension `D₁` at admissible rate
   `f₁ > 0` take `S / f₁ ≥ S / maxRate bath P D₁`, while a joint commit of dimension `D₂` is
   inadmissible at rate `f_req > 0` whenever `maxRepresentableDim bath P f_req < D₂`.
5. **Count form of alignment:** for `N ≥ 1` phases on an `m ≥ 2` grid, `m` of the `m^N`
   configurations are aligned, the aligned fraction is `m^(1 - N)`, and configurations per aligned
   state `m^(N - 1)` is strictly increasing in `N ≥ 1`. -/
theorem rate_dimension_tradeoff {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : PhysicalMatMulFloor.JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : RecordPrice.PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {P f f₁ f_req D₁ D₂ S k : ℝ}
    (hP : 0 < P) (hf : 0 ≤ f) (hD₁ : 0 < D₁) (hD₁₂ : D₁ < D₂)
    (hS : 0 ≤ S) (hf₁ : 0 < f₁) (hadm₁ : powerFloor bath f₁ D₁ ≤ P)
    (hf_req : 0 < f_req) (hsmall : maxRepresentableDim bath P f_req < D₂) (hk : 0 < k)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) :
    (powerFloor bath f ((n * n : ℕ) : ℝ) ≤ f * rec.run.totalHeat ∧
      StrictMono (fun r => powerFloor bath r D₁) ∧
      StrictMonoOn (fun D => powerFloor bath f_req D) (Set.Ici 0)) ∧
    (powerFloor bath (maxRate bath P D₁) D₁ = P ∧
      (∀ r, powerFloor bath r D₁ ≤ P ↔ r ≤ maxRate bath P D₁) ∧
      maxRate bath P D₂ < maxRate bath P D₁ ∧
      coordThroughput bath P D₁ = (2 * P / bitUnit bath) * D₁ ^ (-(1 / 8 : ℝ)) ∧
      coordThroughput bath P D₂ < coordThroughput bath P D₁ ∧
      serialCoordPerHeat bath k = 2 / bitUnit bath) ∧
    (maxRate bath P D₁ / maxRate bath P D₂ = (D₂ / D₁) ^ (9 / 8 : ℝ) ∧
      1 < (D₂ / D₁) ^ (9 / 8 : ℝ)) ∧
    (serialTime S f₁ = S / f₁ ∧
      serialTime S (maxRate bath P D₁) ≤ serialTime S f₁ ∧
      ¬ (powerFloor bath f_req D₂ ≤ P)) ∧
    (Fintype.card {x : Fin N → Fin m // IsAligned x} = m ∧
      Fintype.card (Fin N → Fin m) = m ^ N ∧
      alignedFraction N m = (m : ℝ) ^ (1 - (N : ℤ)) ∧
      configsPerAligned N m = (m : ℝ) ^ (N - 1) ∧
      StrictMonoOn (fun r : ℕ => configsPerAligned r m) (Set.Ici 1)) := by
  have hD₂ : 0 < D₂ := hD₁.trans hD₁₂
  have hm0 : 0 < m := by omega
  have h1 := recorded_commit_power_floor hn rankLower C out hcomp rec hUniform hf
  have h2 := isoPower_throughput_vs_serial bath hP
  have h3 := two_engines_same_power bath hP hD₁ hD₁₂
  have h4 := serial_depth_vs_joint_width bath hP.le hS hD₁ hf₁ hadm₁ hf_req hD₂.le hsmall
  refine ⟨⟨h1, powerFloor_strictMono_rate bath hD₁, powerFloor_strictMonoOn_dim bath hf_req⟩,
    ⟨powerFloor_maxRate bath P hD₁,
      fun _ => powerFloor_le_iff_le_maxRate bath hD₁,
      h2.1 hD₁ hD₂ hD₁₂,
      h2.2.1 D₁ hD₁,
      h2.2.2.1 hD₁ hD₂ hD₁₂,
      h2.2.2.2.2 k hk⟩,
    ⟨h3.1, h3.2.1⟩,
    h4,
    ⟨card_alignedConfigs hN,
      card_phaseConfigs N m,
      alignedFraction_eq hN hm0,
      configsPerAligned_eq hN hm0,
      configsPerAligned_strictMonoOn hm⟩⟩

end Unification.RateDimension
