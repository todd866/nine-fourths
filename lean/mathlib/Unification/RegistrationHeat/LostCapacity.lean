import Unification.RegistrationHeat.EntropyFirstLaw
import Unification.RegistrationHeat.RadiationHorizon
import Unification.RegistrationHeat.LinkArea

/-!
# The horizon's entropy is the outside's lost capacity to register

Premise 6: "the inside count runs on while the outside count stops." At a horizon the outside
registers nothing more of what crosses. The horizon need register nothing: its count is the
registrations the outside can no longer make. Read here (READING, the lead's) as a capacity: the
supremum, over every record the outside could have kept at the horizon's temperature, of the bits
it could have registered from the energy that crossed. Not the tally of any one record.

**§1. The capacity of a heat-law record.** `abstractBits kB T E`: the bits registered over a
stretch by any `RegistrationHeat` at `(k_B, T)` whose heat over the stretch is drawn from at most
`E`. `lostCapacity kB T E` is their supremum.
* `lostCapacity_eq`: for `E ≥ 0` it is `E / (k_B T ln 2)`. Upper bound `bits_le_budget`; the
  supremum is attained by the record that pays exactly the floor (`floorRecord`,
  `lostCapacity_isGreatest`): in the abstract ledger the ceiling is an instance.
* `lostCapacity_of_neg`: for `E < 0` no record qualifies and the capacity is `0`.
* `wholeCapacity_eq`: counted in whole bits, the capacity is `⌊E / (k_B T ln 2)⌋`, attained.
* `lostCapacity_add`, `lostCapacity_sum`, `lostCapacity_mono`: additive over crossings and
  monotone in the energy; `capacityCount`: along any history of nonnegative, nondecreasing crossed
  energy the capacity is a `TickCount` (it never falls), and `capacityLedger` is a reversible
  `RegistrationHeat` saturating `bits_eq_budget_iff` exactly.

**§2. The capacity of the quantum record.** A finite cut with faithful reference state `ρ` (the
equilibrium state, folds 1–2). A crossing takes it to `σ`; the heat drawn is
`k_B T (⟨K_ρ⟩_σ − ⟨K_ρ⟩_ρ)` and the bits registered are `(S(σ) − S(ρ))/ln 2`, the ledger of
section T. A history is any finite family of crossings, each drawing nonnegative heat, the total at
most `E`.
* `qBits_eq`: bits `= heat / (k_B T ln 2) − D(σ ‖ ρ) / ln 2` (section T's first law).
* `quantumCapacity_eq`: if some state takes heat from `ρ` (`CanTakeHeat ρ`), the supremum is
  `E / (k_B T ln 2)`. The lower bound is the quasi-static family: `E` taken in `n` equal crossings
  along the mixture `(1 − ε) ρ + ε τ`, total deficit at most `K / n` (`quasiStatic_bits_ge`).
* `quantum_not_attained`: for `E > 0` no history reaches it: every crossing that draws heat changes
  the state, and every change costs a strictly positive relative entropy.
* `quantumCapacity_of_not_canTakeHeat`: if no state takes heat from `ρ` (the maximally mixed
  reference, for example) the capacity is `0`.
* `capacity_sub_qBits`: the capacity of a crossing's heat less the bits the cut's own state gains
  is exactly `D(σ ‖ ρ)/ln 2`; `quantumCapacity_eq_lostCapacity`: the two ledgers' capacities agree;
  `qHeat_boost`: under `ModularIsBoost` at `T_U` the heat is `κ` times the boost charge gained.

**§3. The capacity ledger at a horizon.** `capacityBits H k`: the lost capacity of `δQ(k)` at
`T_U` (`k_B = 1`).
* `capacity_heat_law_iff`: `δQ = T_U ln 2 · bits` holds exactly where `δQ ≥ 0` (`NullEnergy`). With
  it: `capacity_heat_law`, `toPencilRegistration`, `einstein_of_capacity_area`.
* `capacity_tick_cost`, `energyIsTickCost_capacity`, `lostTicks_capacity`,
  `capacity_lostHeat_eq_boostFlux`: section N's `EnergyIsTickCost` is a theorem of the ledger (the
  capacity per unit label of a crossing of energy `e` is `κ e / (T ln 2)`);
  `energyIsTickCost_iff_capacity`: on the old ledger it says that each emitter's own lost ticks
  are the outside's lost capacity; `capacity_boostFlux`: additive over crossings.
* Light: `capacity_of_stream` (the count of a stream is `(2π/(ħ ln 2)) c N e (ℓ·k)²`, with no
  absorber anywhere), `capacity_eq_absorbers_iff` (it agrees with section N's absorbers' ledger
  exactly when `f = 1`), `capacity_area_law_iff` (the area law reads section N's
  `area_law_iff_fraction` at `f = 1`; `capacity_area_law_iff_absorbed`), `capacity_unabsorbed_pos`
  (light the old ledger left at zero is charged).

**§4. Einstein's equation on the capacity ledger.**
* `einstein_iff_capacity_area`: with `NullEnergy` at every point, Einstein's equation with
  coupling `2π/(ħ σ ln 2)` holds exactly when `capacity = σ δA` on every null generator.
* `CapacityBoundary`, `capacity_area_of_links`, `einstein_of_capacity_links`: with the boundary
  record (`NoInterior`) holding one entry per whole bit of lost capacity, the area statement
  `LinksAreCapacity` (`|δA − a · links gained| < a`) gives the exact `capacity = δA / a`, hence
  Einstein's equation.
* `capacity_area_vs_entropy`: an area statement for the lost capacity and one for the cut's own
  entropy gain differ by exactly `D(σ ‖ ρ)/ln 2` bits.

**§5. The speed limit.** `rateBits`: records that pay at least `π ħ ν / 2` per registration (the
summed form of `speedLimit_energy_ge` at rate `ν`). `rateCapacity_eq`: their supremum is
`E / max (k_B T ln 2) (π ħ ν / 2)`; `rateCapacity_eq_iff`: it is the capacity exactly when
`ν ≤ (2 ln 2 / π) k_B T / ħ`; `thermal_rate_capacity`: at the thermal rate `k_B T / ħ` it is
`(2 ln 2 / π)` of the capacity, strictly less.

**§6. Units.** `capacity_nats`: the capacity in nats, `E / (k_B T)`, has no base;
`baseCapacity_mul_log`: in any base `b > 1` the capacity times `ln b` is the same number. Only a
count of whole units sees the base: `whole_base_matters`.
-/

namespace Unification.RegistrationCore.LostCapacity

open Unification.RegistrationCore Unification.RegistrationCore.TickAction
open MeasurementAsErasure Matrix Filter Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open scoped ComplexOrder

noncomputable section

/-! ## §1. The capacity of a heat-law record -/

/-- The bits a heat-law record at `(k_B, T)` registers over a stretch whose heat is drawn from at
most `E`: the record, its history and the stretch range over everything. -/
def abstractBits (kB T E : ℝ) : Set ℝ :=
  {N | ∃ (P : Type) (_ : Preorder P) (R : RegistrationHeat P) (p q : P),
    R.kB = kB ∧ R.T = T ∧ p ≤ q ∧ R.heat q - R.heat p ≤ E ∧ N = R.count.elapsed p q}

/-- **The lost capacity**: the supremum of `abstractBits`. -/
def lostCapacity (kB T E : ℝ) : ℝ := sSup (abstractBits kB T E)

/-- The floor price of a bit, `k_B T ln 2`. -/
def floorPrice (kB T : ℝ) : ℝ := kB * T * Real.log 2

theorem floorPrice_pos {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) : 0 < floorPrice kB T :=
  mul_pos (mul_pos hk hT) (Real.log_pos one_lt_two)

/-- **THEOREM** (the ceiling). Every element of `abstractBits` is at most `E / (k_B T ln 2)`. -/
theorem abstractBits_le {kB T E N : ℝ} (hN : N ∈ abstractBits kB T E) :
    N ≤ E / floorPrice kB T := by
  obtain ⟨P, _, R, p, q, hk, hT, hpq, hE, rfl⟩ := hN
  have h := bits_le_budget R hpq hE
  rwa [RegistrationHeat.bitCost, hk, hT] at h

/-- The two-moment count `false ↦ 0`, `true ↦ n`. -/
def stepCount {n : ℝ} (hn : 0 ≤ n) : TickCount Bool where
  count b := if b then n else 0
  mono := by
    intro a b h
    cases a <;> cases b
    · exact le_rfl
    · simpa using hn
    · exact absurd h (by decide)
    · exact le_rfl

/-- **CONSTRUCTION** (the record that pays exactly the floor). Two moments; `n` bits; heat
`k_B T ln 2` per bit. -/
def floorRecord {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {n : ℝ} (hn : 0 ≤ n) : RegistrationHeat Bool :=
  RegistrationHeat.ofCount (stepCount hn) hk hT one_pos

theorem floorRecord_elapsed {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {n : ℝ} (hn : 0 ≤ n) :
    (floorRecord hk hT hn).count.elapsed false true = n := by
  simp [floorRecord, RegistrationHeat.ofCount, TickCount.elapsed, stepCount]

theorem floorRecord_heat {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {n : ℝ} (hn : 0 ≤ n) :
    (floorRecord hk hT hn).heat true - (floorRecord hk hT hn).heat false = floorPrice kB T * n := by
  simp [floorRecord, RegistrationHeat.ofCount, stepCount, floorPrice]; ring

theorem floorRecord_reversible {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {n : ℝ} (hn : 0 ≤ n) :
    (floorRecord hk hT hn).Reversible :=
  RegistrationHeat.ofCount_reversible _ hk hT one_pos

/-- **THEOREM** (the ceiling is a record). For `E ≥ 0`, `E / (k_B T ln 2)` is an element of
`abstractBits`: the floor record with that many bits draws exactly `E`. -/
theorem ceiling_mem {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    E / floorPrice kB T ∈ abstractBits kB T E := by
  have hf := floorPrice_pos hk hT
  have hn : 0 ≤ E / floorPrice kB T := div_nonneg hE hf.le
  refine ⟨Bool, inferInstance, floorRecord hk hT hn, false, true, rfl, rfl, by decide, ?_,
    (floorRecord_elapsed hk hT hn).symm⟩
  rw [floorRecord_heat, mul_div_cancel₀ _ hf.ne']

/-- **THEOREM**. For `E ≥ 0` the ceiling is the greatest element. -/
theorem lostCapacity_isGreatest {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    IsGreatest (abstractBits kB T E) (E / floorPrice kB T) :=
  ⟨ceiling_mem hk hT hE, fun _ h => abstractBits_le h⟩

/-- **THEOREM** (the lost capacity). For `E ≥ 0`, `lostCapacity k_B T E = E / (k_B T ln 2)`. -/
theorem lostCapacity_eq {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    lostCapacity kB T E = E / floorPrice kB T :=
  (lostCapacity_isGreatest hk hT hE).csSup_eq

/-- **THEOREM**. No record draws a negative budget (its heat never falls), so for `E < 0` the set
is empty and the capacity is `0`. -/
theorem abstractBits_of_neg {kB T E : ℝ} (hE : E < 0) : abstractBits kB T E = ∅ := by
  ext N
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨P, _, R, p, q, -, -, hpq, hle, -⟩
  have := R.heat_mono hpq
  linarith

theorem lostCapacity_of_neg {kB T E : ℝ} (hE : E < 0) : lostCapacity kB T E = 0 := by
  rw [lostCapacity, abstractBits_of_neg hE, Real.sSup_empty]

/-- **THEOREM**. In general `lostCapacity k_B T E = max E 0 / (k_B T ln 2)`. -/
theorem lostCapacity_eq_max {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (E : ℝ) :
    lostCapacity kB T E = max E 0 / floorPrice kB T := by
  rcases le_or_gt 0 E with hE | hE
  · rw [lostCapacity_eq hk hT hE, max_eq_left hE]
  · rw [lostCapacity_of_neg hE, max_eq_right hE.le, zero_div]

theorem lostCapacity_nonneg {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (E : ℝ) :
    0 ≤ lostCapacity kB T E := by
  rw [lostCapacity_eq_max hk hT]
  exact div_nonneg (le_max_right _ _) (floorPrice_pos hk hT).le

/-- **THEOREM** (additive over crossings). -/
theorem lostCapacity_add {kB T E₁ E₂ : ℝ} (hk : 0 < kB) (hT : 0 < T) (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂) :
    lostCapacity kB T (E₁ + E₂) = lostCapacity kB T E₁ + lostCapacity kB T E₂ := by
  rw [lostCapacity_eq hk hT (add_nonneg h₁ h₂), lostCapacity_eq hk hT h₁, lostCapacity_eq hk hT h₂,
    add_div]

/-- **THEOREM** (additive over any finite family of crossings). -/
theorem lostCapacity_sum {ι : Type*} (s : Finset ι) {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T)
    (E : ι → ℝ) (hE : ∀ i ∈ s, 0 ≤ E i) :
    lostCapacity kB T (∑ i ∈ s, E i) = ∑ i ∈ s, lostCapacity kB T (E i) := by
  rw [lostCapacity_eq hk hT (Finset.sum_nonneg hE), Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => (lostCapacity_eq hk hT (hE i hi)).symm

/-- **THEOREM** (monotone in the energy). -/
theorem lostCapacity_mono {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) : Monotone (lostCapacity kB T) := by
  intro a b h
  rw [lostCapacity_eq_max hk hT, lostCapacity_eq_max hk hT]
  exact div_le_div_of_nonneg_right (max_le_max h le_rfl) (floorPrice_pos hk hT).le

/-- **CONSTRUCTION** (the count never falls). Along any history whose crossed energy is
nondecreasing, the lost capacity is a `TickCount`. -/
def capacityCount {P : Type*} [Preorder P] {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (E : P → ℝ)
    (hE : Monotone E) : TickCount P where
  count p := lostCapacity kB T (E p)
  mono := (lostCapacity_mono hk hT).comp hE

/-- **CONSTRUCTION** (the capacity ledger is a heat-law record). Along a history of nonnegative,
nondecreasing crossed energy `E`, count = lost capacity, heat = energy crossed. -/
def capacityLedger {P : Type*} [Preorder P] {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (E : P → ℝ)
    (hE : Monotone E) (h0 : ∀ p, 0 ≤ E p) : RegistrationHeat P where
  count := capacityCount hk hT E hE
  kB := kB
  kB_pos := hk
  T := T
  T_pos := hT
  ħ := 1
  ħ_pos := one_pos
  heat := E
  clausius p q _ := by
    simp only [TickCount.elapsed, capacityCount]
    rw [lostCapacity_eq hk hT (h0 q), lostCapacity_eq hk hT (h0 p)]
    have hf := floorPrice_pos hk hT
    rw [← sub_div, show T * (kB * Real.log 2 * ((E q - E p) / floorPrice kB T)) = E q - E p by
      unfold floorPrice; field_simp]
  paid_only_registered p q _ h := by
    simp only [TickCount.elapsed, capacityCount] at h
    rw [lostCapacity_eq hk hT (h0 q), lostCapacity_eq hk hT (h0 p), ← sub_div,
      div_eq_zero_iff] at h
    rcases h with h | h
    · exact h
    · exact absurd h (floorPrice_pos hk hT).ne'

/-- **THEOREM**. The capacity ledger is reversible: every bit at the floor. -/
theorem capacityLedger_reversible {P : Type*} [Preorder P] {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T)
    (E : P → ℝ) (hE : Monotone E) (h0 : ∀ p, 0 ≤ E p) :
    (capacityLedger hk hT E hE h0).Reversible := by
  intro p q _
  simp only [capacityLedger, RegistrationHeat.entropy, TickCount.elapsed, capacityCount]
  rw [lostCapacity_eq hk hT (h0 q), lostCapacity_eq hk hT (h0 p), ← sub_div]
  have hf := floorPrice_pos hk hT
  unfold floorPrice at hf ⊢; field_simp

/-- **THEOREM** (saturation, exactly). Over every stretch the capacity ledger registers exactly the
budget bound for the energy that crossed: `bits_eq_budget_iff` holds with `E = ΔE`. -/
theorem capacityLedger_saturates {P : Type*} [Preorder P] {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T)
    (E : P → ℝ) (hE : Monotone E) (h0 : ∀ p, 0 ≤ E p) {p q : P} (hpq : p ≤ q) :
    (capacityLedger hk hT E hE h0).count.elapsed p q =
      (E q - E p) / (capacityLedger hk hT E hE h0).bitCost := by
  have h := (capacityLedger_reversible hk hT E hE h0).heat_eq hpq
  have hb := (capacityLedger hk hT E hE h0).bitCost_pos
  change E q - E p = _ at h
  rw [h, mul_div_cancel_left₀ _ hb.ne']

/-! ### Whole bits -/

/-- The whole bits a heat-law record at `(k_B, T)` registers from at most `E`. -/
def wholeBits (kB T E : ℝ) : Set ℕ := {n | (n : ℝ) ∈ abstractBits kB T E}

/-- The capacity in whole bits. -/
def wholeCapacity (kB T E : ℝ) : ℕ := sSup (wholeBits kB T E)

/-- **THEOREM** (whole bits: the floor). For `E ≥ 0` the whole-bit capacity is
`⌊E / (k_B T ln 2)⌋`, attained. -/
theorem wholeCapacity_isGreatest {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    IsGreatest (wholeBits kB T E) ⌊E / floorPrice kB T⌋₊ := by
  have hf := floorPrice_pos hk hT
  refine ⟨?_, fun n hn => Nat.le_floor (abstractBits_le hn)⟩
  have hn : (0 : ℝ) ≤ (⌊E / floorPrice kB T⌋₊ : ℝ) := Nat.cast_nonneg _
  refine ⟨Bool, inferInstance, floorRecord hk hT hn, false, true, rfl, rfl, by decide, ?_,
    (floorRecord_elapsed hk hT hn).symm⟩
  rw [floorRecord_heat]
  have := Nat.floor_le (div_nonneg hE hf.le)
  calc floorPrice kB T * ⌊E / floorPrice kB T⌋₊ ≤ floorPrice kB T * (E / floorPrice kB T) :=
        mul_le_mul_of_nonneg_left this hf.le
    _ = E := mul_div_cancel₀ _ hf.ne'

theorem wholeCapacity_eq {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    wholeCapacity kB T E = ⌊E / floorPrice kB T⌋₊ :=
  (wholeCapacity_isGreatest hk hT hE).csSup_eq

/-- **THEOREM**. Whole bits lie within one bit below the capacity. -/
theorem wholeCapacity_gap {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    (wholeCapacity kB T E : ℝ) ≤ lostCapacity kB T E ∧
      lostCapacity kB T E - wholeCapacity kB T E < 1 := by
  rw [wholeCapacity_eq hk hT hE, lostCapacity_eq hk hT hE]
  have h0 := div_nonneg hE (floorPrice_pos hk hT).le
  exact ⟨Nat.floor_le h0, by linarith [Nat.lt_floor_add_one (E / floorPrice kB T)]⟩

/-! ## §2. The capacity of the quantum record -/

section Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The heat a crossing draws when it takes the cut from its reference state `ρ` to `σ`: the
modular energy gained, times `k_B T`. `ρ` is the equilibrium state at `T` of the Hamiltonian
`k_B T K_ρ`. -/
def qHeat (kB T : ℝ) (ρ σ : DensityMatrix ι) : ℝ := kB * T * (modEnergy ρ σ - modEnergy ρ ρ)

/-- The bits the cut's state gains: `(S(σ) − S(ρ)) / ln 2`. -/
def qBits (ρ σ : DensityMatrix ι) : ℝ :=
  (vonNeumannEntropy σ - vonNeumannEntropy ρ) / Real.log 2

/-- **THEOREM** (section T's first law, in this ledger). `bits = heat/(k_B T ln 2) − D(σ‖ρ)/ln 2`. -/
theorem qBits_eq {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (ρ σ : DensityMatrix ι) :
    qBits ρ σ = qHeat kB T ρ σ / floorPrice kB T - quantumRelEnt σ ρ / Real.log 2 := by
  have hl := (Real.log_pos one_lt_two).ne'
  unfold qBits qHeat floorPrice
  rw [first_law]
  field_simp

/-- **THEOREM**. Each crossing registers at most the floor count of its heat. -/
theorem qBits_le {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {ρ : DensityMatrix ι} (hf : Faithful ρ)
    (σ : DensityMatrix ι) : qBits ρ σ ≤ qHeat kB T ρ σ / floorPrice kB T := by
  rw [qBits_eq hk hT]
  have := relEnt_nonneg hf σ
  have hl := Real.log_pos one_lt_two
  linarith [div_nonneg this hl.le]

/-- **THEOREM**. Strictly fewer whenever the crossing changes the state. -/
theorem qBits_lt {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {ρ : DensityMatrix ι} (hf : Faithful ρ)
    {σ : DensityMatrix ι} (hσ : σ ≠ ρ) : qBits ρ σ < qHeat kB T ρ σ / floorPrice kB T := by
  rw [qBits_eq hk hT]
  have h0 := (quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful hf σ))
  have hpos : 0 < quantumRelEnt σ ρ := lt_of_le_of_ne h0.1 (fun h => hσ (h0.2.1 h.symm))
  have hl := Real.log_pos one_lt_two
  linarith [div_pos hpos hl]

theorem qHeat_self (kB T : ℝ) (ρ : DensityMatrix ι) : qHeat kB T ρ ρ = 0 := by
  simp [qHeat]

/-- The bits of all histories of crossings from `ρ` at `(k_B, T)`: finitely many crossings, each
drawing nonnegative heat, the total at most `E`. -/
def quantumBits (kB T : ℝ) (ρ : DensityMatrix ι) (E : ℝ) : Set ℝ :=
  {N | ∃ (n : ℕ) (σ : Fin n → DensityMatrix ι), (∀ i, 0 ≤ qHeat kB T ρ (σ i)) ∧
    ∑ i, qHeat kB T ρ (σ i) ≤ E ∧ N = ∑ i, qBits ρ (σ i)}

/-- **The quantum lost capacity**: the supremum of `quantumBits`. -/
def quantumCapacity (kB T : ℝ) (ρ : DensityMatrix ι) (E : ℝ) : ℝ := sSup (quantumBits kB T ρ E)

/-- **THEOREM** (the ceiling). -/
theorem quantumBits_le {kB T E N : ℝ} (hk : 0 < kB) (hT : 0 < T) {ρ : DensityMatrix ι}
    (hf : Faithful ρ) (hN : N ∈ quantumBits kB T ρ E) : N ≤ E / floorPrice kB T := by
  obtain ⟨n, σ, -, hE, rfl⟩ := hN
  calc ∑ i, qBits ρ (σ i) ≤ ∑ i, qHeat kB T ρ (σ i) / floorPrice kB T :=
        Finset.sum_le_sum fun i _ => qBits_le hk hT hf (σ i)
    _ = (∑ i, qHeat kB T ρ (σ i)) / floorPrice kB T := by rw [Finset.sum_div]
    _ ≤ E / floorPrice kB T := div_le_div_of_nonneg_right hE (floorPrice_pos hk hT).le

/-- **THEOREM** (never attained for `E > 0`). Every history registers strictly fewer bits than the
ceiling: either it draws less than `E`, or some crossing draws heat, changes the state, and pays a
positive relative entropy. -/
theorem quantum_not_attained {kB T E N : ℝ} (hk : 0 < kB) (hT : 0 < T) {ρ : DensityMatrix ι}
    (hf : Faithful ρ) (hE : 0 < E) (hN : N ∈ quantumBits kB T ρ E) : N < E / floorPrice kB T := by
  obtain ⟨n, σ, h0, hle, rfl⟩ := hN
  have hfp := floorPrice_pos hk hT
  have hsum : ∑ i, qBits ρ (σ i) ≤ (∑ i, qHeat kB T ρ (σ i)) / floorPrice kB T := by
    rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ => qBits_le hk hT hf (σ i)
  rcases hle.lt_or_eq with hlt | heq
  · exact lt_of_le_of_lt hsum (div_lt_div_of_pos_right hlt hfp)
  · obtain ⟨j, hj⟩ : ∃ j, 0 < qHeat kB T ρ (σ j) := by
      by_contra hno
      push Not at hno
      have : ∑ i, qHeat kB T ρ (σ i) = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hno i) (h0 i)
      linarith
    have hne : σ j ≠ ρ := by
      rintro h; rw [h, qHeat_self] at hj; exact lt_irrefl _ hj
    rw [← heq, Finset.sum_div]
    exact Finset.sum_lt_sum (fun i _ => qBits_le hk hT hf (σ i))
      ⟨j, Finset.mem_univ _, qBits_lt hk hT hf hne⟩

/-- Some state takes heat from `ρ`: `⟨K_ρ⟩_τ > ⟨K_ρ⟩_ρ` for some `τ`. -/
def CanTakeHeat (ρ : DensityMatrix ι) : Prop := ∃ τ : DensityMatrix ι, modEnergy ρ ρ < modEnergy ρ τ

/-- The mixture `(1 − ε) ρ + ε τ`, `0 ≤ ε ≤ 1`. -/
def mix (ρ τ : DensityMatrix ι) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : DensityMatrix ι where
  mat := ((1 - ε : ℝ) : ℂ) • ρ.mat + ((ε : ℝ) : ℂ) • τ.mat
  posSemidef := by
    refine Matrix.PosSemidef.add (ρ.posSemidef.smul ?_) (τ.posSemidef.smul ?_)
    · exact_mod_cast (sub_nonneg.2 h1)
    · exact_mod_cast h0
  trace_eq_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_eq_one, τ.trace_eq_one]
    simp

theorem mix_mat_line (ρ τ : DensityMatrix ι) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (mix ρ τ h0 h1).mat = ρ.mat + (ε : ℂ) • (τ.mat - ρ.mat) := by
  simp only [mix, smul_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  abel

theorem modEnergy_mix (ρ τ : DensityMatrix ι) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    modEnergy ρ (mix ρ τ h0 h1) - modEnergy ρ ρ = ε * (modEnergy ρ τ - modEnergy ρ ρ) := by
  simp only [modEnergy, mix, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- **THEOREM** (the quasi-static family). Take `E ≥ 0` in `n ≥ 1` equal crossings along the
mixture toward `τ`, with `Δ = ⟨K_ρ⟩_τ − ⟨K_ρ⟩_ρ > 0` and `n ≥ E/(k_B T Δ)`. The history draws
exactly `E` and registers at least `E/(k_B T ln 2) − K/n` bits, with
`K = (E/(k_B T Δ))² · Re tr(δ ρ⁻¹ δ) / ln 2`, `δ = τ − ρ`. -/
theorem quasiStatic_bits_ge {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E)
    {ρ τ : DensityMatrix ι} (hf : Faithful ρ) (hτ : modEnergy ρ ρ < modEnergy ρ τ) {n : ℕ}
    (hn : 0 < n) (hlarge : E / (kB * T * (modEnergy ρ τ - modEnergy ρ ρ)) ≤ n) :
    ∃ N ∈ quantumBits kB T ρ E, E / floorPrice kB T -
      (E / (kB * T * (modEnergy ρ τ - modEnergy ρ ρ))) ^ 2 *
        chiDir ρ (τ.mat - ρ.mat) / Real.log 2 / n ≤ N := by
  set Δ := modEnergy ρ τ - modEnergy ρ ρ with hΔ
  have hΔpos : 0 < Δ := sub_pos.2 hτ
  have hkT : 0 < kB * T := mul_pos hk hT
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set ε : ℝ := E / (kB * T * Δ) / n with hε
  have hε0 : 0 ≤ ε := div_nonneg (div_nonneg hE (mul_pos hkT hΔpos).le) hnR.le
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hnR]; exact hlarge
  set σ := mix ρ τ hε0 hε1
  have hheat : qHeat kB T ρ σ = E / n := by
    rw [qHeat, modEnergy_mix, ← hΔ, hε]; field_simp
  have hl := Real.log_pos one_lt_two
  refine ⟨∑ _i : Fin n, qBits ρ σ, ⟨n, fun _ => σ, fun _ => by rw [hheat]; positivity,
    by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hheat];
       rw [mul_div_cancel₀ _ hnR.ne'], rfl⟩, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, qBits_eq hk hT, hheat]
  have hD := (relEnt_le_line hf (mix_mat_line ρ τ hε0 hε1)).2
  have key : (n : ℝ) * (quantumRelEnt σ ρ / Real.log 2) ≤
      (E / (kB * T * Δ)) ^ 2 * chiDir ρ (τ.mat - ρ.mat) / Real.log 2 / n := by
    have h1 : (n : ℝ) * (ε ^ 2 * chiDir ρ (τ.mat - ρ.mat) / Real.log 2) =
        (E / (kB * T * Δ)) ^ 2 * chiDir ρ (τ.mat - ρ.mat) / Real.log 2 / n := by
      rw [hε]; field_simp
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD hl.le) hnR.le
  have e : (n : ℝ) * (E / n / floorPrice kB T - quantumRelEnt σ ρ / Real.log 2) =
      E / floorPrice kB T - n * (quantumRelEnt σ ρ / Real.log 2) := by
    field_simp
  rw [e]; linarith

/-- **THEOREM** (the quantum lost capacity). For a faithful reference state that can take heat and
`E ≥ 0`, the supremum over histories is `E / (k_B T ln 2)`. -/
theorem quantumCapacity_eq {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E)
    {ρ : DensityMatrix ι} (hf : Faithful ρ) (hρ : CanTakeHeat ρ) :
    quantumCapacity kB T ρ E = E / floorPrice kB T := by
  obtain ⟨τ, hτ⟩ := hρ
  have hbdd : BddAbove (quantumBits kB T ρ E) :=
    ⟨E / floorPrice kB T, fun _ h => quantumBits_le hk hT hf h⟩
  refine le_antisymm (csSup_le ?_ fun _ h => quantumBits_le hk hT hf h) ?_
  · -- nonempty: the empty history
    exact ⟨0, 0, Fin.elim0, fun i => i.elim0, by simpa using hE, by simp⟩
  · set K := (E / (kB * T * (modEnergy ρ τ - modEnergy ρ ρ))) ^ 2 *
      chiDir ρ (τ.mat - ρ.mat) / Real.log 2
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (max 1 (E / (kB * T * (modEnergy ρ τ - modEnergy ρ ρ))))
      (|K| / δ))
    have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnpos : 0 < n := by exact_mod_cast (lt_trans zero_lt_one hn1)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    obtain ⟨N, hN, hge⟩ := quasiStatic_bits_ge hk hT hE hf hτ hnpos
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn.le))
    have hKn : K / n ≤ δ := by
      have h2 : |K| / δ < n := lt_of_le_of_lt (le_max_right _ _) hn
      rw [div_le_iff₀ hnR]
      rw [div_lt_iff₀ hδ] at h2
      linarith [le_abs_self K]
    have := le_csSup hbdd hN
    change E / floorPrice kB T - K / n ≤ N at hge
    unfold quantumCapacity
    linarith

/-- **THEOREM** (no heat, no capacity). If no state takes heat from `ρ`, the capacity is `0` for
every `E ≥ 0`. -/
theorem quantumCapacity_of_not_canTakeHeat {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E)
    {ρ : DensityMatrix ι} (hf : Faithful ρ) (hρ : ¬ CanTakeHeat ρ) :
    quantumCapacity kB T ρ E = 0 := by
  simp only [CanTakeHeat, not_exists, not_lt] at hρ
  refine IsGreatest.csSup_eq ⟨⟨0, Fin.elim0, fun i => i.elim0, by simpa using hE, by simp⟩, ?_⟩
  rintro _ ⟨n, σ, h0, -, rfl⟩
  refine Finset.sum_nonpos fun i _ => ?_
  have hle : qHeat kB T ρ (σ i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hk hT).le (sub_nonpos.2 (hρ (σ i)))
  have h := qBits_le hk hT hf (σ i)
  rw [le_antisymm hle (h0 i), zero_div] at h
  exact h

/-- **THEOREM** (the two ledgers agree). The quantum capacity equals the abstract one. -/
theorem quantumCapacity_eq_lostCapacity {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E)
    {ρ : DensityMatrix ι} (hf : Faithful ρ) (hρ : CanTakeHeat ρ) :
    quantumCapacity kB T ρ E = lostCapacity kB T E := by
  rw [quantumCapacity_eq hk hT hE hf hρ, lostCapacity_eq hk hT hE]

/-- **THEOREM** (capacity against the cut's own entropy). For a crossing that draws heat, the lost
capacity of that heat less the bits the cut's state gains is exactly `D(σ ‖ ρ)/ln 2`. -/
theorem capacity_sub_qBits {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (ρ σ : DensityMatrix ι)
    (h0 : 0 ≤ qHeat kB T ρ σ) :
    lostCapacity kB T (qHeat kB T ρ σ) - qBits ρ σ = quantumRelEnt σ ρ / Real.log 2 := by
  rw [lostCapacity_eq hk hT h0, qBits_eq hk hT]; ring

/-- **THEOREM** (section T's horizon ledger in these terms). Under `ModularIsBoost` at
`T = ħκ/2π`, `k_B = 1`, the heat of a crossing is `κ` times the boost charge gained. -/
theorem qHeat_boost {ρ : DensityMatrix ι} (M : ModularIsBoost ρ) {T : ℝ}
    (hT : T = M.ħ * M.κ / (2 * Real.pi)) (σ : DensityMatrix ι) :
    qHeat 1 T ρ σ = M.κ * (boostCharge M σ - boostCharge M ρ) := by
  rw [qHeat, modEnergy_change M σ, hT]
  have := M.ħ_pos.ne'; have := Real.pi_pos.ne'
  field_simp

end Quantum

/-! ## §3. The capacity ledger at a horizon -/

section Horizon

open Jacobson HorizonPencil RadiationHorizon BoundaryRecord

variable {d : ℕ}

/-- **The capacity ledger.** The horizon's count of what crosses the pencil of `k`: the lost
capacity of the energy that crosses, `δQ(k)`, at the horizon's temperature `T_U` (`k_B = 1`).
Nothing in it is registered by the horizon, by the crossing pattern or by an absorber. -/
def capacityBits (H : HorizonGeometry d) (k : Fin d → ℝ) : ℝ := lostCapacity 1 H.TU (H.deltaQ k)

theorem capacityBits_eq_max (H : HorizonGeometry d) (k : Fin d → ℝ) :
    capacityBits H k = max (H.deltaQ k) 0 / (H.TU * Real.log 2) := by
  rw [capacityBits, lostCapacity_eq_max one_pos (horizon_TU_pos H), floorPrice, one_mul]

theorem capacityBits_nonneg (H : HorizonGeometry d) (k : Fin d → ℝ) : 0 ≤ capacityBits H k :=
  lostCapacity_nonneg one_pos (horizon_TU_pos H) _

/-- **THEOREM**. On a null generator `δQ ≥ 0` is the null energy condition. -/
theorem deltaQ_nonneg_iff (H : HorizonGeometry d) {k : Fin d → ℝ} (hk : IsNull k) :
    0 ≤ H.deltaQ k ↔ NullEnergy H k := by
  rw [H.heat_flux k hk, NullEnergy]
  exact mul_nonneg_iff_of_pos_left (mul_pos H.κ_pos H.c_pos)

/-- **THEOREM** (the heat law of the capacity ledger, exactly where it can hold). On a null
generator, `δQ = T_U ln 2 · bits` holds exactly when `δQ ≥ 0`. Where `δQ < 0` (emission) the
capacity is `0`: a supremum of bits cannot be negative. -/
theorem capacity_heat_law_iff (H : HorizonGeometry d) (k : Fin d → ℝ) :
    H.deltaQ k = H.TU * (Real.log 2 * capacityBits H k) ↔ 0 ≤ H.deltaQ k := by
  have hT := horizon_TU_pos H
  have hl := Real.log_pos one_lt_two
  rw [capacityBits_eq_max]
  rcases le_or_gt 0 (H.deltaQ k) with h | h
  · rw [max_eq_left h]; simp only [h, iff_true]; field_simp
  · rw [max_eq_right h.le, zero_div, mul_zero, mul_zero]
    simp only [not_le.2 h, iff_false]; exact h.ne

/-- **THEOREM** (`flux_is_lost_heat` on the capacity ledger, exact). Under the null energy
condition the flux is the floor heat of the lost capacity. -/
theorem capacity_heat_law (H : HorizonGeometry d) {k : Fin d → ℝ} (hk : IsNull k)
    (hN : NullEnergy H k) : H.deltaQ k = H.TU * (Real.log 2 * capacityBits H k) :=
  (capacity_heat_law_iff H k).2 ((deltaQ_nonneg_iff H hk).2 hN)

/-- **CONSTRUCTION**. Under the null energy condition on every null generator, the capacity
ledger with an area law is a `PencilRegistration`: its heat law is a theorem. -/
def toPencilRegistration (H : HorizonGeometry d) (hN : ∀ k, IsNull k → NullEnergy H k)
    (area : ∀ k, IsNull k → Real.log 2 * capacityBits H k = H.η * H.deltaA k) :
    PencilRegistration H where
  bits := capacityBits H
  heat_law k hk := capacity_heat_law H hk (hN k hk)
  area_law := area

/-- **THEOREM** (Einstein at a point, capacity ledger). `d ≥ 3`, the null energy condition and the
area law for the lost capacity. -/
theorem einstein_of_capacity_area (hd : 3 ≤ d) (H : HorizonGeometry d)
    (hN : ∀ k, IsNull k → NullEnergy H k)
    (area : ∀ k, IsNull k → Real.log 2 * capacityBits H k = H.η * H.deltaA k) :
    ∃! f : ℝ, couplingConstant H.ħ H.η • H.T = H.R + f • minkowskiMatrix d :=
  einstein_of_registration hd (toPencilRegistration H hN area)

/-! ### `EnergyIsTickCost` and the boost flux -/

/-- The lost capacity per unit label of a crossing of energy `e` (boost energy `κ e`). -/
def capRate (κ T e : ℝ) : ℝ := lostCapacity 1 T (κ * e)

theorem capRate_eq {κ T e : ℝ} (hκ : 0 < κ) (hT : 0 < T) (he : 0 ≤ e) :
    capRate κ T e = κ * e / (T * Real.log 2) := by
  rw [capRate, lostCapacity_eq one_pos hT (mul_nonneg hκ.le he), floorPrice, one_mul]

/-- **THEOREM** (the tick cost). `κ e = T ln 2 · capRate`: each unit label of lost capacity is paid
at the floor. -/
theorem capacity_tick_cost {κ T e : ℝ} (hκ : 0 < κ) (hT : 0 < T) (he : 0 ≤ e) :
    κ * e = T * Real.log 2 * capRate κ T e := by
  rw [capRate_eq hκ hT he]
  have := Real.log_pos one_lt_two
  field_simp

/-- **THEOREM** (`EnergyIsTickCost` on the capacity ledger). For crossings of one energy
`E₀ ≥ 0` (the form `EnergyIsTickCost` states), the ledger's rate satisfies it, with `τ₀ = 1`. -/
theorem energyIsTickCost_capacity {ι : Type*} (S : Finset ι) {κ T E₀ : ℝ} (hκ : 0 < κ)
    (hT : 0 < T) (hE₀ : 0 ≤ E₀) :
    EnergyIsTickCost S κ T (capRate κ T E₀) 1 (fun _ => E₀) := fun _ _ => by
  rw [div_one]; exact capacity_tick_cost hκ hT hE₀

/-- **THEOREM**. Its lost ticks after a crossing at label `s` on a pencil ending at `q ≥ s` are the
lost capacity of the crossing's boost energy `κ E₀ (q − s)`. -/
theorem lostTicks_capacity {κ T E₀ q s : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hE₀ : 0 ≤ E₀)
    (hqs : s ≤ q) : lostTicksAt (capRate κ T E₀) 1 q s = lostCapacity 1 T (κ * E₀ * (q - s)) := by
  rw [lostTicksAt, capRate_eq hκ hT hE₀,
    lostCapacity_eq one_pos hT (mul_nonneg (mul_nonneg hκ.le hE₀) (sub_nonneg.2 hqs)), floorPrice]
  ring

/-- **THEOREM**. Summed, the floor heat of the lost capacity is the boost flux. -/
theorem capacity_lostHeat_eq_boostFlux {ι : Type*} (S : Finset ι) {κ T E₀ : ℝ} (hκ : 0 < κ)
    (hT : 0 < T) (hE₀ : 0 ≤ E₀) (s : ι → ℝ) (q : ℝ) :
    ∑ i ∈ S, T * Real.log 2 * lostTicksAt (capRate κ T E₀) 1 q (s i) =
      boostFlux S κ (fun _ => E₀) s q :=
  lostTicks_eq_boost (energyIsTickCost_capacity S hκ hT hE₀) s q

/-- **THEOREM** (additive over crossings). For crossings of any energies with nonnegative boost
energy, the lost capacity of the boost flux is the sum of the crossings' lost capacities. -/
theorem capacity_boostFlux {ι : Type*} (S : Finset ι) {κ T : ℝ} (hT : 0 < T) (E s : ι → ℝ)
    (q : ℝ) (h : ∀ i ∈ S, 0 ≤ κ * E i * (q - s i)) :
    lostCapacity 1 T (boostFlux S κ E s q) = ∑ i ∈ S, lostCapacity 1 T (κ * E i * (q - s i)) :=
  lostCapacity_sum S one_pos hT _ h

/-- **THEOREM** (the old ledger's hypothesis, read). At `T = ħκ/2π`, for crossings with
`E i (q − s i) ≥ 0` and `q ≠ s i`, `EnergyIsTickCost` holds exactly when each emitter's own lost
ticks equal the outside's lost capacity of its boost energy. -/
theorem energyIsTickCost_iff_capacity {ι : Type*} {S : Finset ι} {ħ κ T r τ₀ q : ℝ} (hħ : 0 < ħ)
    (hκ : 0 < κ) (hT : T = ħ * κ / (2 * Real.pi)) (E s : ι → ℝ) (hw : ∀ i ∈ S, q - s i ≠ 0)
    (hK : ∀ i ∈ S, 0 ≤ E i * (q - s i)) :
    EnergyIsTickCost S κ T r τ₀ E ↔
      ∀ i ∈ S, lostTicksAt r τ₀ q (s i) = lostCapacity 1 T (κ * (E i * (q - s i))) := by
  have hTpos : 0 < T := by rw [hT]; positivity
  rw [energyIsTickCost_iff_bits hħ hκ hT E s hw]
  refine forall₂_congr fun i hi => ?_
  rw [lostCapacity_eq one_pos hTpos (mul_nonneg hκ.le (hK i hi)), floorPrice, one_mul,
    unruh_floor_bits hħ hκ hT]

/-! ### Light: charged in full -/

theorem capacityBits_of_nonneg (H : HorizonGeometry d) {k : Fin d → ℝ} (h : 0 ≤ H.deltaQ k) :
    capacityBits H k = H.deltaQ k / (H.TU * Real.log 2) := by
  rw [capacityBits_eq_max, max_eq_left h]

/-- **THEOREM** (the count of a stream). For a stream of nonnegative density, the capacity ledger
counts `(2π/(ħ ln 2)) c · N e (ℓ·k)²` on every null generator: it contains no fraction absorbed, no
absorber and no clock of the patterns. -/
theorem capacity_of_stream {H : HorizonGeometry d} (P : StreamPencils H) {k : Fin d → ℝ}
    (hk : IsNull k) (hNe : 0 ≤ P.N * P.e) :
    capacityBits H k = 2 * Real.pi / (H.ħ * Real.log 2) * H.c * (P.N * P.e * (P.ℓ ⬝ᵥ k) ^ 2) := by
  have hQ : H.deltaQ k = H.κ * H.c * (P.N * P.e * (P.ℓ ⬝ᵥ k) ^ 2) := by
    rw [H.heat_flux k hk, P.null_stress]
  have h0 : 0 ≤ H.deltaQ k := by
    rw [hQ]; exact mul_nonneg (mul_pos H.κ_pos H.c_pos).le (mul_nonneg hNe (sq_nonneg _))
  rw [capacityBits_of_nonneg H h0, hQ, H.unruh_temp]
  have := H.κ_pos.ne'; have := H.ħ_pos.ne'; have := Real.pi_pos.ne'
  have := (Real.log_pos one_lt_two).ne'
  field_simp

/-- **THEOREM** (unabsorbed light is charged). Where section N's ledger of the patterns' own
registrations gives light nothing (`r = 0`, count `0`), the capacity ledger counts every crossing
with positive stress. -/
theorem capacity_unabsorbed_pos {H : HorizonGeometry d} (P : StreamPencils H)
    (hr : ∀ k, P.r k = 0) {k : Fin d → ℝ} (hk : IsNull k) (hNe : 0 ≤ P.N * P.e)
    (hpos : 0 < P.N * P.e * (P.ℓ ⬝ᵥ k) ^ 2) :
    P.bits k = 0 ∧ 0 < capacityBits H k := by
  refine ⟨P.unabsorbed_bits_zero hr k, ?_⟩
  rw [capacity_of_stream P hk hNe]
  have := H.ħ_pos; have := H.c_pos; have := Real.pi_pos; have := Real.log_pos one_lt_two
  positivity

/-- **THEOREM** (against the absorbers' ledger). On a null generator with nonzero stress and the
null energy condition, the capacity ledger and section N's absorbers' ledger count the same
exactly when every crossing pattern is absorbed beyond the cut, `f = 1`. -/
theorem capacity_eq_absorbers_iff {H : HorizonGeometry d} {P : StreamPencils H} (A : Absorbers P)
    {k : Fin d → ℝ} (hk : IsNull k) (hT : P.N * P.e * (P.ℓ ⬝ᵥ k) ^ 2 ≠ 0)
    (hN : NullEnergy H k) : capacityBits H k = P.bits k ↔ A.AbsorbedBeyond := by
  rw [← A.flux_iff_absorbed hk hT, capacity_heat_law H hk hN]
  have hTU := horizon_TU_pos H
  have hl := Real.log_pos one_lt_two
  constructor
  · intro h; rw [h]
  · intro h
    have := mul_left_cancel₀ (mul_pos hTU hl).ne' (by linarith : H.TU * Real.log 2 * capacityBits H k =
      H.TU * Real.log 2 * P.bits k)
    exact this

/-- **THEOREM** (what the capacity ledger sources). Under the null energy condition the area law
`bits = σ δA` for the capacity ledger reads `(2π/(ħ ln 2)) k·T k = σ k·R k`: section N's
`area_law_iff_fraction` at `f = 1`. -/
theorem capacity_area_law_iff (H : HorizonGeometry d) (σ : ℝ) {k : Fin d → ℝ} (hk : IsNull k)
    (hN : NullEnergy H k) :
    capacityBits H k = σ * H.deltaA k ↔
      1 * (2 * Real.pi / (H.ħ * Real.log 2)) * (k ⬝ᵥ (H.T *ᵥ k)) = σ * (k ⬝ᵥ (H.R *ᵥ k)) := by
  rw [capacityBits_of_nonneg H ((deltaQ_nonneg_iff H hk).2 hN), H.heat_flux k hk, H.unruh_temp,
    H.raychaudhuri_area k hk]
  have hκ := H.κ_pos.ne'; have hc := H.c_pos.ne'; have hħ := H.ħ_pos.ne'
  have hpi := Real.pi_pos.ne'; have hl := (Real.log_pos one_lt_two).ne'
  have e : H.κ * H.c * (k ⬝ᵥ (H.T *ᵥ k)) / (H.ħ * H.κ / (2 * Real.pi) * Real.log 2) =
      H.c * (1 * (2 * Real.pi / (H.ħ * Real.log 2)) * (k ⬝ᵥ (H.T *ᵥ k))) := by
    field_simp
  rw [e, show σ * (H.c * (k ⬝ᵥ (H.R *ᵥ k))) = H.c * (σ * (k ⬝ᵥ (H.R *ᵥ k))) by ring]
  exact ⟨fun h => mul_left_cancel₀ hc h, fun h => by rw [h]⟩

/-- **THEOREM**. With absorbers at `f = 1`, the capacity ledger's area law and the absorbers'
ledger's area law are the same statement. -/
theorem capacity_area_law_iff_absorbed {H : HorizonGeometry d} {P : StreamPencils H}
    (A : Absorbers P) (hA : A.AbsorbedBeyond) (σ : ℝ) {k : Fin d → ℝ} (hk : IsNull k)
    (hN : NullEnergy H k) :
    capacityBits H k = σ * H.deltaA k ↔ P.bits k = σ * H.deltaA k := by
  rw [capacity_area_law_iff H σ hk hN, A.area_law_iff_fraction σ hk, hA]

/-! ## §4. Einstein's equation on the capacity ledger -/

/-- **THEOREM** (Einstein ⇔ the area statement for the lost capacity). `d ≥ 3`; a region with
`SpacetimeHorizonField`; the null energy condition at every point. Then Einstein's equation with
coupling `2π/(ħ σ ln 2)` holds for some `Λ` exactly when, at every point and on every null
generator, the lost capacity is `σ δA`. -/
theorem einstein_iff_capacity_area {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    {σ : ℝ} (hσ : 0 < σ) (hN : ∀ x k, IsNull k → NullEnergy (F.horizon x) k) :
    (∀ x k, IsNull k → capacityBits (F.horizon x) k = σ * (F.horizon x).deltaA k) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have key := clausius_iff_einstein hd (fieldWithEta F (σ * Real.log 2) (densityEta_pos hσ))
  refine Iff.trans ?_ key
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun hk => ?_
  change capacityBits (F.horizon x) k = σ * (F.horizon x).deltaA k ↔
    (F.horizon x).deltaQ k = (F.horizon x).TU * (σ * Real.log 2) * (F.horizon x).deltaA k
  rw [capacity_heat_law (F.horizon x) hk (hN x k hk)]
  have hT := horizon_TU_pos (F.horizon x)
  have hl := Real.log_pos one_lt_two
  constructor
  · intro h; rw [h]; ring
  · intro h
    apply mul_left_cancel₀ (mul_pos hT hl).ne'
    linarith

/-! ### Whole links -/

/-- The boundary record on a horizon's pencils under the capacity ledger: on each generator
`start k` links, and one entry per whole bit of the outside's lost capacity of what crossed, with
**NAMED HYPOTHESIS** `NoInterior`. The entries are not registrations made by the horizon. -/
structure CapacityBoundary (H : HorizonGeometry d) where
  start : (Fin d → ℝ) → ℕ
  O : Type
  storage : ∀ k, Storage (Fin (start k) ⊕ Fin (wholeCapacity 1 H.TU (H.deltaQ k))) O
  /-- **NAMED HYPOTHESIS** (`NoInterior`). -/
  noInterior : ∀ k, (storage k).NoInterior

namespace CapacityBoundary

variable {H : HorizonGeometry d} (B : CapacityBoundary H)

/-- Links gained over the pencil of `k`. -/
def linkGain (k : Fin d → ℝ) : ℕ := (B.storage k).links - B.start k

/-- **THEOREM**. The links gained are the whole bits of lost capacity. -/
theorem linkGain_eq (k : Fin d → ℝ) : B.linkGain k = wholeCapacity 1 H.TU (H.deltaQ k) := by
  simp [linkGain, (B.storage k).links_eq_card (B.noInterior k), Fintype.card_sum]

/-- **CONSTRUCTION**. Every horizon carries one (one outside mode, one link per entry). -/
def mk' (H : HorizonGeometry d) (s : (Fin d → ℝ) → ℕ) : CapacityBoundary H where
  start := s
  O := Unit
  storage _ := ⟨fun _ => {()}, fun _ => ∅⟩
  noInterior _ _ := ⟨by simp, rfl⟩

end CapacityBoundary

/-- **NAMED HYPOTHESIS** (`LinksAreCapacity`): on every null generator the horizon geometry's area
change is `a ×` the links gained, to within one link's area. On this ledger the links gained are
the whole bits of the outside's lost capacity (`linkGain_eq`), so this is "links cut = lost
capacity". -/
def LinksAreCapacity {H : HorizonGeometry d} (B : CapacityBoundary H) (a : ℝ) : Prop :=
  ∀ k, IsNull k → |H.deltaA k - a * B.linkGain k| < a

/-- **THEOREM**. Rescaling a null generator by `t ≠ 0` multiplies `δQ` by `t²`. -/
theorem deltaQ_smul (H : HorizonGeometry d) {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ}
    (ht : t ≠ 0) : H.deltaQ (t • k) = t ^ 2 * H.deltaQ k := by
  rw [H.heat_flux _ (deltaA_smul H hk ht).1, H.heat_flux k hk, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **THEOREM** (bounded ⇒ equal for quadratics). Two functions homogeneous of degree `2` along null
rays that differ by less than `B` on every null generator are equal on every null generator. -/
theorem quadratic_bounded_eq (H : HorizonGeometry d) (f g : (Fin d → ℝ) → ℝ)
    (hf : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → f (t • k) = t ^ 2 * f k)
    (hg : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → g (t • k) = t ^ 2 * g k) {B : ℝ}
    (hB : ∀ k, IsNull k → |f k - g k| < B) : ∀ k, IsNull k → f k = g k := by
  intro k hk
  by_contra hne
  have hpos : 0 < |f k - g k| := abs_pos.2 (sub_ne_zero.2 hne)
  have hB0 : 0 < B := lt_of_le_of_lt (abs_nonneg _) (hB k hk)
  set s : ℝ := B / |f k - g k| + 1
  have hs : 0 < s := by positivity
  set t := Real.sqrt s
  have ht0 : t ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have ht2 : t ^ 2 = s := Real.sq_sqrt hs.le
  have h := hB (t • k) (deltaA_smul H hk ht0).1
  rw [hf k hk t ht0, hg k hk t ht0, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg t), ht2] at h
  have : s * |f k - g k| = B + |f k - g k| := by
    simp only [s]; field_simp
  linarith

/-- **THEOREM** (the exact area statement from whole links). Under the null energy condition and
`LinksAreCapacity B a`, the lost capacity is exactly `δA / a` on every null generator. -/
theorem capacity_area_of_links {H : HorizonGeometry d} (B : CapacityBoundary H) {a : ℝ}
    (ha : 0 < a) (hN : ∀ k, IsNull k → NullEnergy H k) (hM : LinksAreCapacity B a) :
    ∀ k, IsNull k → capacityBits H k = 1 / a * H.deltaA k := by
  have hcap : ∀ k, IsNull k → capacityBits H k = H.deltaQ k / (H.TU * Real.log 2) := fun k hk =>
    capacityBits_of_nonneg H ((deltaQ_nonneg_iff H hk).2 (hN k hk))
  refine quadratic_bounded_eq H (capacityBits H) (fun k => 1 / a * H.deltaA k) ?_ ?_ (B := 2) ?_
  · intro k hk t ht
    rw [hcap _ (deltaA_smul H hk ht).1, hcap k hk, deltaQ_smul H hk ht]; ring
  · intro k hk t ht
    show 1 / a * H.deltaA (t • k) = t ^ 2 * (1 / a * H.deltaA k)
    rw [(deltaA_smul H hk ht).2]; ring
  · intro k hk
    have h0 : 0 ≤ H.deltaQ k := (deltaQ_nonneg_iff H hk).2 (hN k hk)
    have hw := B.linkGain_eq k
    have hgap := wholeCapacity_gap one_pos (horizon_TU_pos H) h0
    change (wholeCapacity 1 H.TU (H.deltaQ k) : ℝ) ≤ capacityBits H k ∧
      capacityBits H k - wholeCapacity 1 H.TU (H.deltaQ k) < 1 at hgap
    have hm := hM k hk
    rw [hw] at hm
    have e : H.deltaA k - a * (wholeCapacity 1 H.TU (H.deltaQ k) : ℝ) =
        a * (1 / a * H.deltaA k - wholeCapacity 1 H.TU (H.deltaQ k)) := by
      field_simp
    rw [e, abs_mul, abs_of_pos ha] at hm
    have hm' : |1 / a * H.deltaA k - wholeCapacity 1 H.TU (H.deltaQ k)| < 1 := by
      by_contra hc; push Not at hc; nlinarith
    rw [abs_lt] at hm' ⊢
    constructor <;> linarith [hgap.1, hgap.2]

/-- **THEOREM** (Einstein's equation on the capacity ledger, from whole links). `d ≥ 3`; a region
with `SpacetimeHorizonField`; the null energy condition at every point; at every point a boundary
record with `NoInterior` holding one entry per whole bit of lost capacity, and `LinksAreCapacity`
at one area per link `a`. Then Einstein's equation holds with coupling `2π a/(ħ ln 2)`. No
`flux_is_lost_heat`, `Reversible`, `EnergyIsTickCost`, `CrossedAreLost` or `FluxIsBoostEnergy`
is assumed. -/
theorem einstein_of_capacity_links {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (hN : ∀ x k, IsNull k → NullEnergy (F.horizon x) k) (B : ∀ x, CapacityBoundary (F.horizon x))
    {a : ℝ} (ha : 0 < a) (hM : ∀ x, LinksAreCapacity (B x) a) :
    ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ (1 / a * Real.log 2) • F.T x :=
  (einstein_iff_capacity_area hd F (by positivity) hN).1 fun x =>
    capacity_area_of_links (B x) ha (hN x) (hM x)

/-- **THEOREM** (the first law of a cut against the area statement). If one crossing takes the
cut's reference state `ρ` to `σ` and draws heat, the area statement for the lost capacity and the
area statement for the cut's own entropy gain differ by exactly `D(σ ‖ ρ)/ln 2` bits. -/
theorem capacity_area_vs_entropy {ι : Type*} [Fintype ι] [DecidableEq ι] {kB T : ℝ} (hk : 0 < kB)
    (hT : 0 < T) (ρ σ : DensityMatrix ι) (h0 : 0 ≤ qHeat kB T ρ σ) {σA δA : ℝ}
    (harea : lostCapacity kB T (qHeat kB T ρ σ) = σA * δA) :
    σA * δA - qBits ρ σ = quantumRelEnt σ ρ / Real.log 2 := by
  rw [← harea]; exact capacity_sub_qBits hk hT ρ σ h0

end Horizon

/-! ## §5. The speed limit: a rate against a count -/

/-- The price of a registration at rate `ν`: the larger of Landauer's floor and the
Margolus–Levitin floor `π ħ ν / 2` (`speedLimit_energy_ge`). -/
def ratePrice (kB T ħ ν : ℝ) : ℝ := max (floorPrice kB T) (Real.pi * ħ * ν / 2)

/-- The bits of heat-law records that register at rate `ν`: besides the heat law, each
registration pays at least `π ħ ν / 2` (the summed form of `speedLimit_energy_ge`). -/
def rateBits (kB T ħ ν E : ℝ) : Set ℝ :=
  {N | ∃ (P : Type) (_ : Preorder P) (R : RegistrationHeat P) (p q : P),
    R.kB = kB ∧ R.T = T ∧ p ≤ q ∧ R.heat q - R.heat p ≤ E ∧
    Real.pi * ħ * ν / 2 * R.count.elapsed p q ≤ R.heat q - R.heat p ∧ N = R.count.elapsed p q}

/-- The capacity of records registering at rate `ν`. -/
def rateCapacity (kB T ħ ν E : ℝ) : ℝ := sSup (rateBits kB T ħ ν E)

/-- **CONSTRUCTION**. A two-moment record of `n` bits paying `m ≥ k_B T ln 2` per bit. -/
def priceRecord {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {m : ℝ} (hm : floorPrice kB T ≤ m) {n : ℝ}
    (hn : 0 ≤ n) : RegistrationHeat Bool where
  count := stepCount hn
  kB := kB
  kB_pos := hk
  T := T
  T_pos := hT
  ħ := 1
  ħ_pos := one_pos
  heat b := if b then m * n else 0
  clausius p q h := by
    cases p <;> cases q
    · simp [TickCount.elapsed]
    · simp only [TickCount.elapsed, stepCount, ite_true, Bool.false_eq_true, ite_false, sub_zero]
      have := mul_le_mul_of_nonneg_right hm hn
      unfold floorPrice at this; linarith
    · exact absurd h (by decide)
    · simp [TickCount.elapsed]
  paid_only_registered p q h h0 := by
    cases p <;> cases q
    · simp
    · simp only [TickCount.elapsed, stepCount, ite_true, Bool.false_eq_true, ite_false,
        sub_zero] at h0 ⊢
      rw [h0, mul_zero]
    · exact absurd h (by decide)
    · simp

theorem ratePrice_pos {kB T ħ ν : ℝ} (hk : 0 < kB) (hT : 0 < T) : 0 < ratePrice kB T ħ ν :=
  lt_of_lt_of_le (floorPrice_pos hk hT) (le_max_left _ _)

/-- **THEOREM** (the rate-limited capacity). For `E ≥ 0`, records registering at rate `ν` reach
at most, and some reach exactly, `E / max (k_B T ln 2) (π ħ ν / 2)`. -/
theorem rateCapacity_isGreatest {kB T ħ ν E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    IsGreatest (rateBits kB T ħ ν E) (E / ratePrice kB T ħ ν) := by
  have hp := ratePrice_pos (ħ := ħ) (ν := ν) hk hT
  constructor
  · have hn : 0 ≤ E / ratePrice kB T ħ ν := div_nonneg hE hp.le
    refine ⟨Bool, inferInstance, priceRecord hk hT (le_max_left _ (Real.pi * ħ * ν / 2)) hn,
      false, true, rfl, rfl, by decide, ?_, ?_, ?_⟩
    · simp only [priceRecord, ite_true, Bool.false_eq_true, ite_false, sub_zero]
      exact (mul_div_cancel₀ E hp.ne').le
    · simp only [priceRecord, TickCount.elapsed, stepCount, ite_true, Bool.false_eq_true,
        ite_false, sub_zero]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hn
    · simp [priceRecord, TickCount.elapsed, stepCount]
  · rintro _ ⟨P, _, R, p, q, hkR, hTR, hpq, hle, hrate, rfl⟩
    have hfl := R.heat_ge_bitCost hpq
    rw [RegistrationHeat.bitCost, hkR, hTR] at hfl
    have hc := R.count.elapsed_nonneg hpq
    rw [le_div_iff₀ hp, ratePrice, mul_comm, max_mul_of_nonneg _ _ hc]
    exact le_trans (max_le (by unfold floorPrice; linarith) hrate) hle

theorem rateCapacity_eq {kB T ħ ν E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    rateCapacity kB T ħ ν E = E / ratePrice kB T ħ ν :=
  (rateCapacity_isGreatest hk hT hE).csSup_eq

/-- **THEOREM** (the capacity is reached exactly up to the crossover). For `E > 0`, the records at
rate `ν` reach the lost capacity exactly when `ν ≤ (2 ln 2/π) k_B T/ħ`. -/
theorem rateCapacity_eq_iff {kB T ħ ν E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) (hE : 0 < E) :
    rateCapacity kB T ħ ν E = lostCapacity kB T E ↔
      ν ≤ 2 * Real.log 2 / Real.pi * (kB * T / ħ) := by
  rw [rateCapacity_eq hk hT hE.le, lostCapacity_eq hk hT hE.le, ← landauer_dominates_iff hħ]
  have hp := ratePrice_pos (ħ := ħ) (ν := ν) hk hT
  have hf := floorPrice_pos hk hT
  rw [div_eq_div_iff hp.ne' hf.ne', mul_comm E, mul_comm E]
  rw [mul_left_inj' hE.ne', ratePrice, eq_comm, max_eq_left_iff]
  exact Iff.rfl

/-- **THEOREM** (at the thermal rate). At one registration per thermal time, `ν = k_B T/ħ`, the
records reach `(2 ln 2/π)` of the lost capacity, strictly less for `E > 0`. -/
theorem thermal_rate_capacity {kB T ħ E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) (hE : 0 < E) :
    rateCapacity kB T ħ (kB * T / ħ) E = 2 * Real.log 2 / Real.pi * lostCapacity kB T E ∧
      rateCapacity kB T ħ (kB * T / ħ) E < lostCapacity kB T E := by
  have hl := Real.log_pos one_lt_two
  have hpi := Real.pi_pos
  have hlt : Real.log 2 < Real.pi / 2 := by
    have := Real.log_two_lt_d9; have := Real.pi_gt_three; linarith
  have hprice : ratePrice kB T ħ (kB * T / ħ) = Real.pi * kB * T / 2 := by
    rw [ratePrice, max_eq_right]
    · field_simp
    · rw [floorPrice, show Real.pi * ħ * (kB * T / ħ) / 2 = kB * T * (Real.pi / 2) by field_simp]
      exact mul_le_mul_of_nonneg_left hlt.le (mul_pos hk hT).le
  rw [rateCapacity_eq hk hT hE.le, lostCapacity_eq hk hT hE.le, hprice, floorPrice]
  constructor
  · field_simp
  · rw [div_lt_div_iff_of_pos_left hE (by positivity) (by positivity)]
    nlinarith [mul_pos hk hT]

/-! ## §6. Units: the capacity in nats has no base -/

/-- The capacity counted in units of base `b`: `E / (k_B T ln b)`. -/
def baseCapacity (b kB T E : ℝ) : ℝ := E / (kB * T * Real.log b)

/-- **THEOREM**. In nats the capacity is `E / (k_B T)`. -/
theorem capacity_nats {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    lostCapacity kB T E * Real.log 2 = E / (kB * T) := by
  rw [lostCapacity_eq hk hT hE, floorPrice]
  have := (Real.log_pos one_lt_two).ne'
  field_simp

/-- **THEOREM** (the base is a unit). In every base `b > 1` the capacity times `ln b` is the same
number of nats. -/
theorem baseCapacity_mul_log {b kB T E : ℝ} (hb : 1 < b) (hk : 0 < kB) (hT : 0 < T) :
    baseCapacity b kB T E * Real.log b = E / (kB * T) := by
  have := (Real.log_pos hb).ne'
  unfold baseCapacity; field_simp

theorem lostCapacity_eq_base_two {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    lostCapacity kB T E = baseCapacity 2 kB T E := by
  rw [lostCapacity_eq hk hT hE, floorPrice, baseCapacity]

/-- **THEOREM** (only whole units see the base). At `E = k_B T ln 2` the whole-bit capacity holds
`ln 2` nats and the whole-trit capacity holds none. -/
theorem whole_base_matters {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) :
    (⌊baseCapacity 2 kB T (kB * T * Real.log 2)⌋₊ : ℝ) * Real.log 2 = Real.log 2 ∧
      (⌊baseCapacity 3 kB T (kB * T * Real.log 2)⌋₊ : ℝ) * Real.log 3 = 0 := by
  have hkT := (mul_pos hk hT).ne'
  have hl2 := Real.log_pos one_lt_two
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  constructor
  · rw [baseCapacity, div_self (by positivity), Nat.floor_one]; simp
  · have : baseCapacity 3 kB T (kB * T * Real.log 2) = Real.log 2 / Real.log 3 := by
      unfold baseCapacity; field_simp
    rw [this, Nat.floor_eq_zero.2 ((div_lt_one hl3).2 h23)]; simp

end

end Unification.RegistrationCore.LostCapacity

#print axioms Unification.RegistrationCore.LostCapacity.floorPrice_pos
#print axioms Unification.RegistrationCore.LostCapacity.abstractBits_le
#print axioms Unification.RegistrationCore.LostCapacity.floorRecord_elapsed
#print axioms Unification.RegistrationCore.LostCapacity.floorRecord_heat
#print axioms Unification.RegistrationCore.LostCapacity.floorRecord_reversible
#print axioms Unification.RegistrationCore.LostCapacity.ceiling_mem
#print axioms Unification.RegistrationCore.LostCapacity.lostCapacity_isGreatest
#print axioms Unification.RegistrationCore.LostCapacity.lostCapacity_eq
#print axioms Unification.RegistrationCore.LostCapacity.abstractBits_of_neg
#print axioms Unification.RegistrationCore.LostCapacity.lostCapacity_of_neg
#print axioms Unification.RegistrationCore.LostCapacity.lostCapacity_eq_max
#print axioms Unification.RegistrationCore.LostCapacity.lostCapacity_nonneg
#print axioms Unification.RegistrationCore.LostCapacity.lostCapacity_add
#print axioms Unification.RegistrationCore.LostCapacity.lostCapacity_sum
#print axioms Unification.RegistrationCore.LostCapacity.lostCapacity_mono
#print axioms Unification.RegistrationCore.LostCapacity.capacityLedger_reversible
#print axioms Unification.RegistrationCore.LostCapacity.capacityLedger_saturates
#print axioms Unification.RegistrationCore.LostCapacity.wholeCapacity_isGreatest
#print axioms Unification.RegistrationCore.LostCapacity.wholeCapacity_eq
#print axioms Unification.RegistrationCore.LostCapacity.wholeCapacity_gap
#print axioms Unification.RegistrationCore.LostCapacity.qBits_eq
#print axioms Unification.RegistrationCore.LostCapacity.qBits_le
#print axioms Unification.RegistrationCore.LostCapacity.qBits_lt
#print axioms Unification.RegistrationCore.LostCapacity.qHeat_self
#print axioms Unification.RegistrationCore.LostCapacity.quantumBits_le
#print axioms Unification.RegistrationCore.LostCapacity.quantum_not_attained
#print axioms Unification.RegistrationCore.LostCapacity.mix_mat_line
#print axioms Unification.RegistrationCore.LostCapacity.modEnergy_mix
#print axioms Unification.RegistrationCore.LostCapacity.quasiStatic_bits_ge
#print axioms Unification.RegistrationCore.LostCapacity.quantumCapacity_eq
#print axioms Unification.RegistrationCore.LostCapacity.quantumCapacity_of_not_canTakeHeat
#print axioms Unification.RegistrationCore.LostCapacity.quantumCapacity_eq_lostCapacity
#print axioms Unification.RegistrationCore.LostCapacity.capacity_sub_qBits
#print axioms Unification.RegistrationCore.LostCapacity.qHeat_boost
#print axioms Unification.RegistrationCore.LostCapacity.capacityBits_eq_max
#print axioms Unification.RegistrationCore.LostCapacity.capacityBits_nonneg
#print axioms Unification.RegistrationCore.LostCapacity.deltaQ_nonneg_iff
#print axioms Unification.RegistrationCore.LostCapacity.capacity_heat_law_iff
#print axioms Unification.RegistrationCore.LostCapacity.capacity_heat_law
#print axioms Unification.RegistrationCore.LostCapacity.einstein_of_capacity_area
#print axioms Unification.RegistrationCore.LostCapacity.capRate_eq
#print axioms Unification.RegistrationCore.LostCapacity.capacity_tick_cost
#print axioms Unification.RegistrationCore.LostCapacity.energyIsTickCost_capacity
#print axioms Unification.RegistrationCore.LostCapacity.lostTicks_capacity
#print axioms Unification.RegistrationCore.LostCapacity.capacity_lostHeat_eq_boostFlux
#print axioms Unification.RegistrationCore.LostCapacity.capacity_boostFlux
#print axioms Unification.RegistrationCore.LostCapacity.energyIsTickCost_iff_capacity
#print axioms Unification.RegistrationCore.LostCapacity.capacityBits_of_nonneg
#print axioms Unification.RegistrationCore.LostCapacity.capacity_of_stream
#print axioms Unification.RegistrationCore.LostCapacity.capacity_unabsorbed_pos
#print axioms Unification.RegistrationCore.LostCapacity.capacity_eq_absorbers_iff
#print axioms Unification.RegistrationCore.LostCapacity.capacity_area_law_iff
#print axioms Unification.RegistrationCore.LostCapacity.capacity_area_law_iff_absorbed
#print axioms Unification.RegistrationCore.LostCapacity.einstein_iff_capacity_area
#print axioms Unification.RegistrationCore.LostCapacity.CapacityBoundary.linkGain_eq
#print axioms Unification.RegistrationCore.LostCapacity.deltaQ_smul
#print axioms Unification.RegistrationCore.LostCapacity.quadratic_bounded_eq
#print axioms Unification.RegistrationCore.LostCapacity.capacity_area_of_links
#print axioms Unification.RegistrationCore.LostCapacity.einstein_of_capacity_links
#print axioms Unification.RegistrationCore.LostCapacity.capacity_area_vs_entropy
#print axioms Unification.RegistrationCore.LostCapacity.ratePrice_pos
#print axioms Unification.RegistrationCore.LostCapacity.rateCapacity_isGreatest
#print axioms Unification.RegistrationCore.LostCapacity.rateCapacity_eq
#print axioms Unification.RegistrationCore.LostCapacity.rateCapacity_eq_iff
#print axioms Unification.RegistrationCore.LostCapacity.thermal_rate_capacity
#print axioms Unification.RegistrationCore.LostCapacity.capacity_nats
#print axioms Unification.RegistrationCore.LostCapacity.baseCapacity_mul_log
#print axioms Unification.RegistrationCore.LostCapacity.lostCapacity_eq_base_two
#print axioms Unification.RegistrationCore.LostCapacity.whole_base_matters
