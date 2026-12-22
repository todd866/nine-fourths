import Chapters.S7_DimensionalClassification

/-!
# Chapter 8: Ensemble Scaling, Tick-Fraction Heat Density, and Concrete Incompatibility

Distills the spine into sharp ensemble-level theorems and an explicit premise-free witness:

1. **Ensemble bridge heat scaling (`ensemble_bridge_heat_scaling`):** across an ensemble of `N > 0`
   heterogeneous sites with transition widths `m i > b`, routing every site through its finite
   Goldilocks mediator (`k = m i`) strictly lowers total thermodynamic cost versus forcing every
   site through a fixed crust-width bridge (`k = b`), with exact additive savings
   `∑ i, (1 - α) * (m i - b) * k_B T ln 2`.
2. **Tick-fraction heat density and conditional EoS proxy (`ensemble_tick_fraction_heat_density`):**
   for a population of `N > 0` anchor sites, mean Landauer heat density per site scales strictly
   monotonically with the active tick fraction `activeCount / N` and vanishes iff all sites remain
   in silent reversible holds. Under a linear positive coupling `w_eff = -1 + c * q` (`c > 0`),
   any nonzero active tick fraction lifts `w_eff > -1`, relaxing monotonically toward `-1` as
   dissipative ticks freeze out.
3. **Explicit misaligned-projection witness (`oscillator_projection_incompatibility`):**
   on a 2-bit system (`Fin 2 → Bool`), two 1-bit misaligned projections (`x 0` and
   `xor (x 0) (x 1)`) satisfy every hypothesis of `crust_translation_via_finite_sa_bubble` with
   zero external physical assumptions beyond a thermal bath and `0 < α < 1`.

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S8

open DimensionalUnification.S0 DimensionalUnification.S2 DimensionalUnification.S3
open DimensionalUnification.S4 DimensionalUnification.S5 DimensionalUnification.S6
open DimensionalUnification.S7
open scoped BigOperators

/-! ## Section 1: Ensemble Bridge Heat Scaling -/

/-- **Ensemble Goldilocks savings:** across `N > 0` heterogeneous sites with `b < m i`, using
each site's finite mediator `k = m i` yields exact summed heat savings
`∑ i, (1 - α) * (m i - b) * k_B T ln 2 > 0` over forcing every site through a `b`-bit crust
bridge. -/
theorem ensemble_bridge_heat_scaling
    {bath : ThermalBath} {N b : ℕ} {m : Fin N → ℕ} {α : ℝ}
    (hN : 0 < N) (hbm : ∀ i : Fin N, b < m i) (_hα0 : 0 < α) (hα1 : α < 1) :
    (∑ i : Fin N, totalBridgeFloor bath (m i) α b -
        ∑ i : Fin N, totalBridgeFloor bath (m i) α (m i) =
      ∑ i : Fin N, (1 - α) * ((m i - b : ℕ) : ℝ) * (bath.kT * Real.log 2)) ∧
    0 < ∑ i : Fin N, (1 - α) * ((m i - b : ℕ) : ℝ) * (bath.kT * Real.log 2) ∧
    ∑ i : Fin N, totalBridgeFloor bath (m i) α (m i) <
      ∑ i : Fin N, totalBridgeFloor bath (m i) α b := by
  have hu : 0 < bath.kT * Real.log 2 := mul_pos bath.hkT (Real.log_pos (by norm_num))
  have hterm : ∀ i : Fin N,
      totalBridgeFloor bath (m i) α b - totalBridgeFloor bath (m i) α (m i) =
        (1 - α) * ((m i - b : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
    intro i
    unfold totalBridgeFloor bridgeErasureFloor
    have hcast : ((m i - b : ℕ) : ℝ) = (m i : ℝ) - (b : ℝ) := Nat.cast_sub (hbm i).le
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
    rw [hcast]
    ring
  have hsum_eq :
      ∑ i : Fin N, totalBridgeFloor bath (m i) α b -
          ∑ i : Fin N, totalBridgeFloor bath (m i) α (m i) =
        ∑ i : Fin N, (1 - α) * ((m i - b : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hpos_term : ∀ i : Fin N, 0 < (1 - α) * ((m i - b : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
    intro i
    exact mul_pos (mul_pos (by linarith) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hbm i)))) hu
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum_pos : 0 < ∑ i : Fin N, (1 - α) * ((m i - b : ℕ) : ℝ) * (bath.kT * Real.log 2) :=
    Finset.sum_pos (fun i _ => hpos_term i) hne
  exact ⟨hsum_eq, hsum_pos, by linarith⟩

/-! ## Section 2: Tick-Fraction Heat Density and Conditional EoS Proxy -/

/-- Number of sites registering a dissipative anchor tick in a snapshot of `N` sites. -/
def activeCount {N : ℕ} (active : Fin N → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => active i = true)).card

/-- Mean Landauer heat density per site for a `b`-bit anchor across `N` sites. -/
noncomputable def ensembleHeatDensity {N : ℕ} (bath : ThermalBath) (b : ℕ)
    (active : Fin N → Bool) : ℝ :=
  ((activeCount active : ℝ) / (N : ℝ)) * ((b : ℝ) * (bath.kT * Real.log 2))

/-- Conditional effective equation-of-state proxy `w_eff = -1 + c * q` linking a dissipative
heat density `q` to departure from a static vacuum constant `w = -1`. -/
def effectiveEoS (c q : ℝ) : ℝ := -1 + c * q

/-- **Tick-fraction heat density and relaxation toward `w = -1`:**
for `N > 0`, `b > 0`, and positive coupling `c > 0`:
1. heat density vanishes iff every site is in a silent reversible hold (`activeCount = 0`);
2. heat density increases strictly with the active tick count;
3. `w_eff = -1` iff `activeCount = 0`;
4. any nonzero dissipative tick fraction yields `-1 < w_eff`. -/
theorem ensemble_tick_fraction_heat_density
    {bath : ThermalBath} {N b : ℕ} {c : ℝ}
    (hN : 0 < N) (hb : 0 < b) (hc : 0 < c) :
    (∀ active : Fin N → Bool,
      ensembleHeatDensity bath b active = 0 ↔ activeCount active = 0) ∧
    (∀ a₁ a₂ : Fin N → Bool,
      activeCount a₁ < activeCount a₂ →
      ensembleHeatDensity bath b a₁ < ensembleHeatDensity bath b a₂) ∧
    (∀ active : Fin N → Bool,
      effectiveEoS c (ensembleHeatDensity bath b active) = -1 ↔ activeCount active = 0) ∧
    (∀ active : Fin N → Bool,
      0 < activeCount active →
      -1 < effectiveEoS c (ensembleHeatDensity bath b active)) := by
  have hu : 0 < bath.kT * Real.log 2 := mul_pos bath.hkT (Real.log_pos (by norm_num))
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hunit : 0 < (b : ℝ) * (bath.kT * Real.log 2) := mul_pos hb_pos hu
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hzero : ∀ active : Fin N → Bool,
      ensembleHeatDensity bath b active = 0 ↔ activeCount active = 0 := by
    intro active
    unfold ensembleHeatDensity
    rw [mul_eq_zero]
    constructor
    · rintro (hdiv | hbu)
      · rw [div_eq_zero_iff] at hdiv
        rcases hdiv with hcnt | hNz
        · exact_mod_cast hcnt
        · exact absurd hNz hN_pos.ne'
      · exact absurd hbu hunit.ne'
    · intro h0
      left
      simp [h0]
  have hmono : ∀ a₁ a₂ : Fin N → Bool,
      activeCount a₁ < activeCount a₂ →
      ensembleHeatDensity bath b a₁ < ensembleHeatDensity bath b a₂ := by
    intro a₁ a₂ hlt
    unfold ensembleHeatDensity
    have hlt_r : (activeCount a₁ : ℝ) < (activeCount a₂ : ℝ) := Nat.cast_lt.mpr hlt
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt_r hN_pos) hunit
  have heos_eq : ∀ active : Fin N → Bool,
      effectiveEoS c (ensembleHeatDensity bath b active) = -1 ↔ activeCount active = 0 := by
    intro active
    unfold effectiveEoS
    constructor
    · intro h
      have hcq : c * ensembleHeatDensity bath b active = 0 := by linarith
      exact (hzero active).mp ((mul_eq_zero.mp hcq).resolve_left hc.ne')
    · intro h0
      rw [(hzero active).mpr h0]
      ring
  have heos_gt : ∀ active : Fin N → Bool,
      0 < activeCount active →
      -1 < effectiveEoS c (ensembleHeatDensity bath b active) := by
    intro active hpos
    unfold effectiveEoS ensembleHeatDensity
    have hq_pos : 0 < ((activeCount active : ℝ) / (N : ℝ)) * ((b : ℝ) * (bath.kT * Real.log 2)) :=
      mul_pos (div_pos (Nat.cast_pos.mpr hpos) hN_pos) hunit
    linarith [mul_pos hc hq_pos]
  exact ⟨hzero, hmono, heos_eq, heos_gt⟩

/-! ## Section 3: Explicit 2-Bit Misaligned-Projection Witness -/

/-- **Explicit oscillator/basis projection incompatibility witness:** on a 2-bit joint state
(`Fin 2 → Bool`), the two 1-bit readouts `π₁ x := x 0` and `π₂ x := xor (x 0) (x 1)` have no
direct 1-bit translator, force mandatory erasure heat for every 1-bit bridge, and are bridged
losslessly at the unique Goldilocks thermodynamic minimum by a finite 2-bit mediator (`W = Fin 2 → Bool`). -/
theorem oscillator_projection_incompatibility
    {bath : ThermalBath} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let π₁ : (Fin 2 → Bool) → Bool := fun x => x 0
    let π₂ : (Fin 2 → Bool) → Bool := fun x => xor (x 0) (x 1)
    (¬ ∃ τ : Bool → Bool, ∀ x, τ (π₁ x) = π₂ x) ∧
    (∀ k : ℕ, k ≤ 1 →
      (∀ enc : (Fin 2 → Bool) → (Fin k → Bool), ∃ x y, x ≠ y ∧ enc x = enc y) ∧
      (∀ proc : CrossSpaceProcess (Fin 2 → Bool) (Fin k → Bool) bath,
        proc.initial = uniformBits 2 →
        0 < ((2 - k : ℕ) : ℝ) * (bath.kT * Real.log 2) ∧
        ((2 - k : ℕ) : ℝ) * (bath.kT * Real.log 2) ≤ proc.heat)) ∧
    (Finite (Fin 2 → Bool) ∧
      (∃ (embed : (Fin 2 → Bool) ↪ (Fin 2 → Bool)) (decode : (Fin 2 → Bool) → Bool),
        ∀ x, decode (embed x) = π₂ x) ∧
      (∀ (S : WavepulseStage (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2 → Bool))
         (ρ : ProbDist ((Fin 2 → Bool) × (Fin 2 → Bool))),
         shannonEntropy (ρ.mapEquiv S.stageEquiv) = shannonEntropy ρ) ∧
      (∀ k : ℕ, k ≠ 2 → totalBridgeFloor bath 2 α 2 < totalBridgeFloor bath 2 α k)) ∧
    (∀ E_max : ℝ, ∃ k : ℕ, E_max < totalBridgeFloor bath 2 α k) := by
  let π₁ : (Fin 2 → Bool) → Bool := fun x => x 0
  let π₂ : (Fin 2 → Bool) → Bool := fun x => xor (x 0) (x 1)
  have hcap : Fintype.card Bool < 2 ^ 2 := by decide
  have hincompat : ∃ x₁ x₂ : Fin 2 → Bool, π₁ x₁ = π₁ x₂ ∧ π₂ x₁ ≠ π₂ x₂ := by
    refine ⟨fun _ => false, fun i => if i = 0 then false else true, rfl, ?_⟩
    decide
  exact crust_translation_via_finite_sa_bubble (bath := bath) (b := 1) (m := 2) (α := α)
    π₁ π₂ (by decide) hα0 hα1 hcap hcap hincompat

end DimensionalUnification.S8
